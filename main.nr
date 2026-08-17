use ::poseidon::poseidon::bn254;
use ::sha256::digest as sha256_digest;
use ::std;

mod circuit_profile;
use circuit_profile::{
    COMPONENT_COUNT, EQ_PAIR_COUNT, PRESENTATION_COUNT, RANGE_SLOT_COUNT, T, TREE_DEPTH,
    ZERO_REF_COUNT,
};

// helper constant to identify the numeric Literal component by quad position in the 5-tuple data model
global OBJECT_CORE_SLOT: u32 = 2;

// numeric encoding used by range proofs
fn component_hash_u64_be(value: u64) -> Field {
    let bytes: [u8; 8] = (value as Field).to_be_bytes();
    let digest: [u8; 32] = sha256_digest(bytes);
    Field::from_be_bytes::<32>(digest)
}

// 5-tuple "leaf" hash
fn hash_leaf(components: [Field; T]) -> Field {
    bn254::hash_5(components)
}

// binary merkle tree "step" hash
fn merkle_step(left: Field, right: Field) -> Field {
    bn254::hash_2([left, right])
}

// optimization: bottum up tree reconstruction, more performant for larger datasets?
// recompute a merkle root from a leaf, issuer index, and merkle path
fn verify_merkle_path(leaf: Field, idx: Field, path: [Field; TREE_DEPTH]) -> Field {
    let idx_bits: [bool; TREE_DEPTH] = idx.to_le_bits();
    let mut current = leaf;

    for level in 0..TREE_DEPTH {
        let sibling = path[level];
        let is_right = idx_bits[level] as Field;
        let left = (1 - is_right) * current + is_right * sibling;
        let right = is_right * current + (1 - is_right) * sibling;
        current = merkle_step(left, right);
    }

    current
}

//optimizations?: range helper code
// safety check: issuer index fits within TREE_DEPTH bits,
// constrains a private merkle leaf index, as 0 <= index < 2^TREE_DEPTH
fn assert_issuer_index_in_range(index: Field) {
    let index_bits: [bool; TREE_DEPTH] = index.to_le_bits(); // TODO: little endian verstehen: “Little-endian” means index_bits[0] is the 2^0 bit, index_bits[1] is the 2^1 bit, and so on.
    let mut reconstructed: Field = 0;
    let mut power_of_two: Field = 1;

    for level in 0..TREE_DEPTH {
        reconstructed += (index_bits[level] as Field) * power_of_two;
        power_of_two *= 2;
    }

    assert(index == reconstructed);
}
// Alt optimization?
// Avoided duplicate issuer_index.to_le_bits() per row by reusing the same bits for index-range checking and Merkle path direction
/* fn assert_issuer_index_in_range(index: Field) -> [bool; TREE_DEPTH] {
    let index_bits: [bool; TREE_DEPTH] = index.to_le_bits();
    let mut reconstructed: Field = 0;
    let mut power_of_two: Field = 1;

    for level in 0..TREE_DEPTH {
        reconstructed += (index_bits[level] as Field) * power_of_two;
        power_of_two *= 2;
    }

    assert(index == reconstructed);
    index_bits
} */
//

// Constraint: Nonzero public component must equal the private tuple component;
// zero public components (hidden terms) do not assert private equality.
fn assert_public_terms_open_private_tuple(pub_terms: [Field; T], priv_terms: [Field; T]) {
    for slot in 0..T {
        let pub_term = pub_terms[slot];
        let priv_term = priv_terms[slot];
        assert(pub_term * (priv_term - pub_term) == 0);
    }
}

#[test]
fn accepts_matching_public_object_suffix_opening() {
    let public_tuple: [Field; T] = [0, 0, 0, 17, 0];
    let private_tuple: [Field; T] = [1, 2, 3, 17, 4];
    assert_public_terms_open_private_tuple(public_tuple, private_tuple);
}

#[test(should_fail)]
fn rejects_false_public_object_suffix_opening() {
    let public_tuple: [Field; T] = [0, 0, 0, 17, 0];
    let private_tuple: [Field; T] = [1, 2, 3, 19, 4];
    assert_public_terms_open_private_tuple(public_tuple, private_tuple);
}

// flattens priv_terms[row][slot] into one component array, with: row * T + slot
fn flatten_private_terms(values: [[Field; T]; PRESENTATION_COUNT]) -> [Field; COMPONENT_COUNT] {
    let mut components = [0; COMPONENT_COUNT];

    for row in 0..PRESENTATION_COUNT {
        for slot in 0..T {
            components[row * T + slot] = values[row][slot];
        }
    }

    components
}

// Constraint for equality relation:
// eq_left_refs and eq_right_refs point at two hidden tuple components
fn assert_equality_pairs(
    eq_left_refs: [u32; EQ_PAIR_COUNT],
    eq_right_refs: [u32; EQ_PAIR_COUNT],
    priv_terms: [[Field; T]; PRESENTATION_COUNT],
) {
    let components = flatten_private_terms(priv_terms); // flatten

    for pair_index in 0..EQ_PAIR_COUNT {
        let left_ref = eq_left_refs[pair_index];
        let right_ref = eq_right_refs[pair_index];
        assert(left_ref < COMPONENT_COUNT); // safety check: references to components are bound
        assert(right_ref < COMPONENT_COUNT); // safety check: references to components are bound
        assert(components[left_ref] == components[right_ref]); // asserts equality of private terms
    }
}

fn assert_zero_refs(
    zero_refs: [u32; ZERO_REF_COUNT],
    priv_terms: [[Field; T]; PRESENTATION_COUNT],
) {
    let components = flatten_private_terms(priv_terms);

    for ref_index in 0..ZERO_REF_COUNT {
        let zero_ref = zero_refs[ref_index];
        assert(zero_ref < COMPONENT_COUNT);
        assert(components[zero_ref] == 0);
    }
}

// Constraint lower-bound range relation:
// Asserts selected object_core equals Hash(u64_be(range_value));
// checks range_value >= range_lower_bound.
fn assert_lower_bound_range_u64(
    range_row_ref: u32,
    range_lower_bound: u64,
    range_value: u64,
    priv_terms: [[Field; T]; PRESENTATION_COUNT],
) {
    assert(range_row_ref < PRESENTATION_COUNT); // safety check: references to quads are bound

    let selected_object_core = priv_terms[range_row_ref][OBJECT_CORE_SLOT]; // TODO: change to "2" and remove the global variable?
    let computed_object_core = component_hash_u64_be(range_value);

    assert(computed_object_core == selected_object_core);
    assert(range_value >= range_lower_bound);
}

fn main(
    // Public inputs
    pub_key_x: pub [u8; 32],
    pub_key_y: pub [u8; 32],
    pub_terms: pub [[Field; T]; PRESENTATION_COUNT],
    eq_left_refs: pub [u32; EQ_PAIR_COUNT],
    eq_right_refs: pub [u32; EQ_PAIR_COUNT],
    zero_refs: pub [u32; ZERO_REF_COUNT],
    range_row_refs: pub [u32; RANGE_SLOT_COUNT],
    range_lower_bounds: pub [u64; RANGE_SLOT_COUNT],
    // Private inputs
    root: Field,
    signature: [u8; 64],
    priv_terms: [[Field; T]; PRESENTATION_COUNT],
    issuer_indices: [Field; PRESENTATION_COUNT],
    merkle_paths: [[Field; TREE_DEPTH]; PRESENTATION_COUNT],
    range_values: [u64; RANGE_SLOT_COUNT],
) {
    // verify issuer ECDSA signature over the merkle root
    let root_bytes: [u8; 32] = root.to_be_bytes();
    let valid_signature =
        std::ecdsa_secp256k1::verify_signature(pub_key_x, pub_key_y, signature, root_bytes);
    assert(valid_signature);

    // for each public 5-tuple, check:
    // (1) public openings, (2) leaf hash, and (3) merkle path proof
    for quad_index in 0..PRESENTATION_COUNT {
        assert_issuer_index_in_range(issuer_indices[quad_index]); // safety check: issuer index is bound by tree depth
        // (1)
        assert_public_terms_open_private_tuple(pub_terms[quad_index], priv_terms[quad_index]);
        // (2)
        let leaf = hash_leaf(priv_terms[quad_index]);
        // (3)
        let computed_root =
            verify_merkle_path(leaf, issuer_indices[quad_index], merkle_paths[quad_index]);
        assert(computed_root == root);
    }

    // apply all equality pair proofs
    assert_equality_pairs(eq_left_refs, eq_right_refs, priv_terms);
    assert_zero_refs(zero_refs, priv_terms);

    // apply all lower bound range proofs
    for range_index in 0..RANGE_SLOT_COUNT {
        assert_lower_bound_range_u64(
            range_row_refs[range_index],
            range_lower_bounds[range_index],
            range_values[range_index],
            priv_terms,
        );
    }
}
