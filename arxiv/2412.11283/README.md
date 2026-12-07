# Cyclic polytopes through the lens of iterated integrals (`arXiv:2412.11283v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Felix Lotter and Rosa Preiß, *Cyclic polytopes through the lens of iterated integrals* (`arXiv:2412.11283v2`, *Le Matematiche* 80(1), 2025, 365–385).

## Source & Attribution

- **Title**: *Cyclic polytopes through the lens of iterated integrals*
- **Author(s)**: Felix Lotter, Rosa Preiß
- **Copyright**: Copyright © 2025 Felix Lotter, Rosa Preiß (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.11283 (`arXiv:2412.11283v2`); Special volume on Positive Geometry, Le Matematiche 80 (1) (2025), 365-385
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Repairs, scoping, conjectures, and prose remarks (`arXiv:2412.11283v2`)**:
  - `thm:cyclaut` is proved directly for `d ≥ 2` and `n ≥ d + 1` (`thm_cyclaut` in `CyclicClassification.lean`), and disproved for `d = 0, n ≥ 2` (`thm_cyclaut_zero_false`) and `d = 1, n ≥ 4` (`thm_cyclaut_one_false`) in `LowDimErrata.lean`.
  - `prop:convex autos even` part (iv) is proved for `d ≥ 2` (`prop_convex_autos_even` in `EvenStabilizer.lean`), and disproved for `d = 0, n ≥ 4` (`prop_convex_autos_even_zero_false` in `LowDimErrata.lean`); `cor_ev_dim_conv_pres` is proved for all even `d ≥ 0`.
  - `conj:only vol for d+2` is formalized as the predicate `ConjOnlyVolForDPlusTwo d`, proved for `d = 0, 1` (`conjOnlyVolForDPlusTwo_zero`, `conjOnlyVolForDPlusTwo_one`), and disproved at `d = 2` (`conjOnlyVolForDPlusTwo_two_false`) via the degree-6 loop-closure invariant `deg6_2d_word`.
  - `prop:eq rel on pwl` is proved on a nonempty affine-Zariski open locus (`prop_eq_rel_on_pwl`) under the exact necessary and sufficient condition `volStab d n = posMatStab d n` (`d = 0`, `d = 1` with `n ≤ 3`, or `d ≥ 2` with `Even d ∨ Even ((d + 1) / 2) ∨ n ≤ d + 2`), and disproved for `d = 1, n ≥ 4` and odd `d ≥ 3` with `Odd ((d + 1) / 2), n ≥ d + 3`.
  - `thm:abundant invariants` is proved for all `d ≥ 2` (`thm_abundant_invariants`) via explicit symmetrized loop-closure / time-reversal words `symLoopWord d` whose Jacobian determinant along a triangle-chain family is nonsingular, and disproved for `d = 0, 1` (`thm_abundant_invariants_low_dim_false`).
  - Section 5 (Outlook) includes three informal prose items not stated as theorems: the "lowest-degree" minimality remarks for `deg6_2d_word` (`L659`) and the degree-7 generators `deg7_4d_generators` (`L673`), the open question `myproblem` asking for a geometric/combinatorial description of `~` (`L698–700`), and the non-compactness remark contrasting `O_d` Haar averaging with `SL_d` and the positive Grassmannian (`L712–716`). All explicit algebraic/group-invariant results in Section 5 are formalized in `ExplicitExamples.lean` and `VolumeInvariants.lean`.
  - All eleven source-paper statement/proof discrepancies and explicit counterexamples are recorded in [Formalization Notes](#formalization-notes) and proved in [ErrataCounterexamples.lean](Papers/arxiv_2412_11283/ErrataCounterexamples.lean) and [LowDimErrata.lean](Papers/arxiv_2412_11283/LowDimErrata.lean).

## Module Map

- [Papers/arxiv_2412_11283.lean](Papers/arxiv_2412_11283/): Umbrella module importing all 16 formalization modules.
- [Basic.lean](Papers/arxiv_2412_11283/Basic.lean): Piecewise linear paths `plPath`, concatenation `concatPath`, Chen's identity (`chen_identity`), Ree's shuffle identity (`ree_shuffle_identity`), signature polynomial homomorphism `sigPolyHom`, recursive formula (`sigPolyHom_recursive`), degree-3 example (`example_H33_123`), vanishing ideal `plIdeal`, coordinate subalgebra `sigPolyRing`, and quotient isomorphism `sigPolyQuotEquiv` (Sections 1–2).
- [SignatureRings.lean](Papers/arxiv_2412_11283/SignatureRings.lean): Translation and collinear face-map invariances (`sigPolyHom_translation_invariant`, `sigPolyHom_collinear_invariant`), increment-variable factorization `incrementSubstAlgHom`, restriction maps `sigPolyRestrict`, `S_n` permutation action (`permPts`, `permPolyEquiv`), and invariant subalgebra `invWords d n G` (Section 1).
- [CyclicAutomorphisms.lean](Papers/arxiv_2412_11283/CyclicAutomorphisms.lean): Positive matrices `IsPositiveMatrix`, constant-minor-sign matrices `HasConstMinorSign`, stabilizer `posMatStab`, Gale's evenness criterion (`galeEvenness_iff_isFacet`, `isFacet_iff_exists_galeEvenness`), combinatorial automorphism group `CombAut`, cyclic polytope automorphisms `cyclicPolytopeAut`, and `example_counter_convex` (Section 3).
- [CyclicClassification.lean](Papers/arxiv_2412_11283/CyclicClassification.lean): Direct proof of the Kaibel–Wassmer cyclic-polytope automorphism classification `thm_cyclaut` for `d ≥ 2`, `n ≥ d + 1` (Section 3; low-dimensional failures for `d = 0, 1` are proved in `LowDimErrata.lean`).
- [PositiveMatrices.lean](Papers/arxiv_2412_11283/PositiveMatrices.lean): Sign-switch lemma (`matrix_sign_switch`) and classification of `posMatStab d n` for odd `d` (`prop_convex_autos_odd`) (Section 3).
- [SignedVolume.lean](Papers/arxiv_2412_11283/SignedVolume.lean): Signed volume words `signedVolAt` and `signedVolWord`, increment and cone-minor expansions, polytope volume identity `plSig_signedVolWord_eq_volume_of_isPositive`, pentagonal cyclic rotations (`fig_two_polytope`), moment-curve positivity `isPositive_momentCurve`, and antipode behavior `sigPolyHom_signedVolWord_antipode` (Sections 1 & 4).
- [EvenStabilizer.lean](Papers/arxiv_2412_11283/EvenStabilizer.lean): Classification of `posMatStab d n` for even `d` (`prop_convex_autos_even`, with `2 ≤ d` on part `(iv)`), constant-minor-sign preservation (`cor_ev_dim_conv_pres` for all even `d ≥ 0`), Zariski density of `positiveMatrixCoords` (`dense_affineZariski_positiveMatrixCoords`), and `signedVolWord_mem_posMatStab` (Section 3).
- [GaleBoundary.lean](Papers/arxiv_2412_11283/GaleBoundary.lean): Gale-evenness boundary expansion `plSig_signedVolWord_eq_sum_galeEvenness` of signed volume and permutation polynomial helpers (Section 3).
- [VolumeStabilizer.lean](Papers/arxiv_2412_11283/VolumeStabilizer.lean): Complete classification of the signed-volume stabilizer `volStab d n` and repaired Zariski-open volume equivalence `prop_eq_rel_on_pwl` (Section 3).
- [LoopClosureAntipode.lean](Papers/arxiv_2412_11283/LoopClosureAntipode.lean): Time-reversal invariants `timeRevInv`, weak Chen–Chow theorem (`weak_chen_chow`), loop-closure adjoints and `loopClosureInv`, cyclic rotations, and `fig_2polytope_loopClosure` (Section 4).
- [AbundantInvariants.lean](Papers/arxiv_2412_11283/AbundantInvariants.lean): Explicit symmetrized loop-closure / time-reversal words `symLoopWord d` (`d ≥ 2`) and closed triangle-chain signature evaluations (Section 4).
- [AbundantInvariantsJacobian.lean](Papers/arxiv_2412_11283/AbundantInvariantsJacobian.lean): Proof of `algebraicIndependent_symLoopWord` (`d ≥ 2`) via the Jacobian matrix (Section 4).
- [ExplicitExamples.lean](Papers/arxiv_2412_11283/ExplicitExamples.lean): Degree-6 2D invariant `deg6_2d_word`, concatenation square `signedVol3 • signedVol3 ∈ I(PL^3_5)`, degree-7 4D generators `deg7_4d_generators ⊆ I(PL^4_6)`, and orthogonal Reynolds operator `orthogonalReynolds` (Sections 4–5).
- [VolumeInvariants.lean](Papers/arxiv_2412_11283/VolumeInvariants.lean): Ring of volume invariants `invWordsAll d`, `ConjOnlyVolForDPlusTwo` (and proofs at `d = 0, 1`), `prop_inv_geq3_odd`, `prop_inv_loopclosure_timerev`, main abundance theorem `thm_abundant_invariants` (`2 ≤ d`), induced equivalence `pathVolEquiv`, Reynolds preservation `orthogonalReynolds_mem_invWords_image`, `invWords_full_perm_eq_bot`, `invWords_cycleRight_eq_loopClosureInv`, and `invWords_dihedral_eq` (Sections 4–5).
- [LowDimErrata.lean](Papers/arxiv_2412_11283/LowDimErrata.lean): Formalized counterexamples and witnesses for source-paper discrepancies §§7–11 (antipode sign exponent typo, `d = 0, 1` abundance, unital `Inv^d(S_n) = ℝ · 1`, and low-dimensional failures of `thm:cyclaut` and `prop:convex autos even` (iv)).
- [ErrataCounterexamples.lean](Papers/arxiv_2412_11283/ErrataCounterexamples.lean): Formalized counterexamples and witnesses for source-paper discrepancies §§1–6 (re-exporting `LowDimErrata.lean`).

### Supporting `PaperLib/` Modules

- [PathSignature.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/BoundedVariation/Polygonal/PathSignature.lean) (`PathSignature`): Iterated integrals on piecewise `C¹` paths, Chen's identity, Ree's shuffle identity, polygonal signatures, and weak Chen–Chow density.
- [SimplexVolume.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Convex/Polytope/SimplexVolume.lean) (`Affine.Simplex`, `Convex`): Bordered vertex matrices, simplex volumes, cone-pulling triangulations, and hyperplane/Gale facet criteria.
- [AlgebraicIndependence.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/Jacobian/AlgebraicIndependence.lean) (`MvPolynomial`, `Subalgebra`): Jacobian criterion and infinite algebraic independence in subalgebra-ideal intersections.

## Formalization Notes

This file logs mathematical discrepancies identified during formalization of Felix Lotter and Rosa Preiß, *Cyclic polytopes through the lens of iterated integrals* (`arXiv:2412.11283v2`, `lotter-preiss.tex`). Each item is accompanied by a verified counterexample on canonical carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2412_11283/ErrataCounterexamples.lean) and [`LowDimErrata.lean`](Papers/arxiv_2412_11283/LowDimErrata.lean) under standard Lean axioms.

### 1. Conjecture `conj:only vol for d+2` fails at `d = 2` (Section 4, L509–513; Section 5, L697)

- **Source statement**: `conj:only vol for d+2` conjectures that `Inv^d_{d+2} / I(PL^d_{d+2}) ≅ ℝ[H^d_{d+2}(vol_d)] ⊆ S^d[x₁, ..., x_{d+2}]`, or equivalently `Inv^d_{d+2} = span{(vol_d)^{⧢k} : k ≥ 0} ⊕ I(PL^d_{d+2})`. Consequently, Section 5 (L697) remarks that if the conjecture holds, any two `d`-polytopes with `d + 2` vertices and equal signed volume would be equivalent under `~`.
- **Discrepancy**: While the conjecture holds for `d = 0` (`conjOnlyVolForDPlusTwo_zero`) and `d = 1` (`conjOnlyVolForDPlusTwo_one`), it fails at `d = 2` (`n = 4` vertices). The degree-6 invariant `deg6_2d_word ∈ Inv^2 ⊆ Inv^2_4` (`deg6_2d_word_mem_invWordsAll`, displayed at L659–667) evaluates differently on two `4`-vertex planar paths `xAZ2 = ![![0,0], ![2,0], ![2,2], ![0,2]]` and `xBZ2 = ![![0,0], ![4,0], ![4,2], ![4,2]]` that have the same signed area (`2! * ⟨S(X), vol_2⟩ = 8`), yielding `720 * ⟨S(xAZ2), deg6_2d_word⟩ = 0 ≠ 30720 = 720 * ⟨S(xBZ2), deg6_2d_word⟩`.
- **Formalized witnesses**: `pathVolEquiv_same_vol_four_false_twoD`, `conjOnlyVolForDPlusTwo_two_false` in `ErrataCounterexamples.lean`.

### 2. Macaulay2 example in `d = 3, n = 4` (Section 4, L515–556)

- **Source statement**: For `d = 3, n = 4`, the example displays two linear combinations of words `w₁` (degree 5, L518) and `w₂` (degree 6, L519–525) in `Inv^3_4` together with their claimed polynomial images under `H^3_4` in `a_i = x_{i+1} - x_i` (L530–538 and L544–552).
- **Discrepancy**: The displayed polynomials (`m2H1` and `m2H2`) are indeed `A₄`-invariant signature polynomials (`m2H1, m2H2 ∈ invariantPolySubalgebra 3 4 (posMatStab 3 4)`), factoring as `det(a₁, a₂, a₃)` times symmetric polynomials in the third coordinates `x_{i,3}`. However, neither word `w₁` (`m2W1`) nor `w₂` (`m2W2`) lies in `invWords 3 4 (posMatStab 3 4)`: on the `4`-point moment-curve configuration `m2PtsZ` and its cyclic `3`-cycle permutation `m2PermPtsZ` under `m2Sigma ∈ A₄`, `360 * ⟨S(m2PtsZ), m2W1⟩ = 630600 ≠ 238200 = 360 * ⟨S(m2PermPtsZ), m2W1⟩` and `720 * ⟨S(m2PtsZ), m2W2⟩ = -10218960 ≠ 3261600 = 720 * ⟨S(m2PermPtsZ), m2W2⟩`. In particular, `sigPolyHom 3 4 m2W1 ≠ m2H1` and `sigPolyHom 3 4 m2W2 ≠ m2H2`.
- **Formalized witness**: `macaulay2_w1_w2_errata` in `ErrataCounterexamples.lean`.

### 3. Triangulation inequality step in the proof of `prop:eq rel on pwl` (Section 3, L484)

- **Source statement**: In the proof of `prop:eq rel on pwl`, after choosing `X` with positive maximal minors and `σ ∈ S_n \ C^d_n` whose matrix `σ.X` has a negative maximal minor, a triangulation `S` of `P = conv(x₁, ..., x_n)` containing that simplex is chosen and `vol'_d(X) = ∑_{Δ ∈ S} det(1, x_{i^Δ_1}, ..., x_{i^Δ_{d+1}})`. L484 argues: *"But by construction `vol'_d(σ.X)` is strictly bounded by the volume of `P` (since at least one minor appearing in the sum will be negative)"*.
- **Discrepancy**: Up to the omitted `d!` normalization (`vol'_d(X) = d! * vol(P)` when `X` is positive), having a negative minor in the triangulation sum does not force `vol'_d(σ.X) < d! * vol(P)`. Since `vol'_d` agrees identically with `⟨S(·), vol_d⟩`, negative and positive minor shifts can cancel across the triangulation. Explicitly, on the `6`-point moment-curve polytope `mc26` in `ℝ²` (`IsPositiveMatrix mc26`) with the `4`-simplex triangulation `triSimplex` (`{0,1,2}`, `{2,3,4}`, `{0,4,5}`, `{0,2,4}`), the permutation `triSigma = (1 3 4 2) ∉ C^2_6` makes the `{0,2,4}`-minor negative (`-12`), yet `∑_k det(borderedVertexMatrix (permPts triSigma mc26 ∘ f_k)) = 2! * vol(conv(mc26))`.
- **Formalized witness**: `proof_step_vol_prime_not_strict` in `ErrataCounterexamples.lean`.

### 4. `prop:eq rel on pwl` fails for `d = 1, n ≥ 4` (Section 3, L463–469)

- **Source statement**: For all `n ≥ d + 1`, there exists a nonempty Zariski open `O ⊆ ℝ^{d × n}` on which `⟨S(X), vol_d⟩ = ⟨S(σ.X), vol_d⟩ ↔ σ ∈ C^d_n`.
- **Discrepancy**: When `d = 1` and `n ≥ 4`, `⟨S(X), vol_1⟩ = x_n - x_1` depends only on the first and last vertices, so `volStab 1 n = {σ ∈ S_n : σ(0) = 0 ∧ σ(n - 1) = n - 1}`, whereas `posMatStab 1 n = ⊥`. Every interior permutation (such as `Equiv.swap 1 2`) preserves `vol_1` identically yet lies outside `C^1_n`, so no nonempty set `O ⊆ (ℝ¹)^n` satisfies the equivalence. (For `d = 1` and `n ∈ {2, 3}`, `volStab 1 n = ⊥ = posMatStab 1 n` and the proposition holds.)
- **Formalized witness & repair**: `not_prop_eq_rel_on_pwl_one` in `ErrataCounterexamples.lean`; sharp repair `prop_eq_rel_on_pwl` in `VolumeStabilizer.lean`.

### 5. `prop:eq rel on pwl` fails for odd `d ≥ 3` with `Odd ((d + 1) / 2)` (`d ≡ 1 mod 4`) and `n ≥ d + 3` (Section 3, L463–469)

- **Source statement**: Same proposition for all `n ≥ d + 1`.
- **Discrepancy**: For odd `d ≥ 3` with `Odd ((d + 1) / 2)` and `n ≥ d + 3`, `posMatStab d n = ⊥`, whereas `g = Equiv.swap 0 (n - 1) * Fin.revPerm` reverses the path orientation modulo the `(0, n - 1)` cone boundary effect, preserving `vol_d` identically (`volStab d n = Subgroup.zpowers g ≅ ℤ/2`, proved in `volStab_odd_ge_odd_eq`). Thus `g ∈ volStab d n \ posMatStab d n`, and no nonempty set `O ⊆ (ℝ^d)^n` satisfies the equivalence.
- **Formalized witness & repair**: `not_prop_eq_rel_on_pwl_odd_ge` in `ErrataCounterexamples.lean`; sharp characterization `volStab_eq_posMatStab` and repaired `prop_eq_rel_on_pwl` in `VolumeStabilizer.lean`.

### 6. Inline corollary at the end of Section 3 fails at `d = 5, n = 8` (Section 3, L492–494)

- **Source statement**: *"In particular, away from some exceptional closed set, we have the implication `⟨S(X), vol_d⟩ = ⟨S(σ.X), vol_d⟩ ⇒ ∀ w ∈ Inv^d, ⟨S(X), w⟩ = ⟨S(σ.X), w⟩` for all `X`."*
- **Discrepancy**: In addition to omitting the quantifier over `σ`, the implication itself fails on every nonempty affine-Zariski open subset `O ⊆ (ℝ⁵)⁸` (`d = 5, n = 8`, where `(5 + 1) / 2 = 3` is odd). The degree-8 word `w₅ = vol_4(1,2,3,4) • vol_4(1,2,3,4)` belongs to `I(PL^5_7)` (since a path of `6` segments vanishes on concatenation of two `4`-letter alternating products) and to `Inv^5_{≥ 8} = ℝ⟨1,…,5⟩`, hence `w₅ ∈ Inv^5`. Yet `σ = Equiv.swap 0 7 * Fin.revPerm ∈ volStab 5 8` preserves `vol_5` identically while changing `H^5_8(w₅)` at an explicit `8`-point configuration (`0` vs `1/2`), so `⟨S(X), w₅⟩ ≠ ⟨S(σ.X), w₅⟩` on a dense Zariski-open locus intersecting every nonempty Zariski open `O`.
- **Formalized witness**: `not_inline_corollary_L492` in `ErrataCounterexamples.lean`.

### 7. Antipode sign exponent typo (Section 4, L559)

- **Source statement**: L559 writes that the antipode `A` of `ℝ⟨1, …, d⟩` sends a word `w` to `(-1)^{d+1} w'` where `w'` is obtained by reversing the letters of `w`.
- **Discrepancy**: The antipode sign depends on the word length `k` (`(-1)^k w'`), not on the dimension `d` (`(-1)^{d+1}`). For instance, in `d = 3`, the length-1 word `1` satisfies `A(1) = -1 ≠ (-1)^{3+1} • 1 = +1`.
- **Formalized witness**: `antipode_formula_typo` in `LowDimErrata.lean` (re-exported by `ErrataCounterexamples.lean`; `LoopClosureAntipode.lean` and `SignedVolume.lean` use the exact Hopf antipode `TauCeti.ShuffleTensorWords.antipode` with exponent `k`, giving `sigPolyHom_signedVolWord_antipode` with `(-1)^d` on `vol_d`).

### 8. `thm:abundant invariants` fails at `d = 0` and `d = 1` (Introduction L152–154; Section 4, L631–634)

- **Source statement**: *"For any `d`, `Inv^d_{≥ d+3} ∩ I(PL^d_{d+2})` (and in particular `Inv^d`) contains infinitely many algebraically independent elements (with respect to the shuffle product) and is thus in particular infinitely generated as a (shuffle) subalgebra of `ℝ⟨1, …, d⟩`."*
- **Discrepancy**: For `d = 0`, `ℝ⟨⟩_⊔ ≅ ℝ`, so `Inv^0 = ⊤ ≅ ℝ` is finitely generated over `ℝ`. For `d = 1`, `ℝ⟨1⟩_⊔ ≅ ℝ[X]` (`stwOneAlgEquivPolynomial`), `I(PL^1_3) = ⊥` (`plIdeal_one_eq_bot`), and `Inv^1 = ⊤ ≅ ℝ[X]` (since `(1 + 1) / 2 = 1` is odd and `C^1_2 = C^1_3 = ⊥`), so `Inv^1` is generated by a single element `vol_1` and has no infinite algebraically independent subset (indeed `Inv^1_{≥ 4} ∩ I(PL^1_3) = {0}`). The theorem holds for all `d ≥ 2` (`thm_abundant_invariants` in `VolumeInvariants.lean`).
- **Formalized witness**: `thm_abundant_invariants_low_dim_false` in `LowDimErrata.lean`.

### 9. `Inv^d(S_n)` is `ℝ · 1 = ⊥`, not `{0}` (Section 5, L720–722)

- **Source statement**: *"If we were to consider the maximal choice `G_n = S_n`, then `Inv^d(G)` would be the zero subring."*
- **Discrepancy**: As a unital subalgebra of `ℝ⟨1, …, d⟩_⊔`, `Inv^d(S_n)` is the minimal subalgebra `⊥ = ℝ · 1 ≠ {0}` (spanned by the empty word `1`, since `⟨S(X), 1⟩ = 1` for every path `X`). Only its reduced (counit-zero / positive-degree) ideal `Inv^d(S_n) ∩ ker(ε)` is `{0}` (`eq_zero_of_mem_invWordsFull_counit_zero` in `VolumeInvariants.lean`).
- **Formalized witness**: `invWordsFull_contains_one` in `LowDimErrata.lean`.

### 10. `thm:cyclaut` fails at `d = 0, n ≥ 2` and `d = 1, n ≥ 4` (Section 3, L381–394)

- **Source statement**: `thm:cyclaut` states the Kaibel–Wassmer table for the combinatorial automorphism group `Aut(P)` of a cyclic `d`-polytope with `n` points (`S_n` for `n = d + 1`, `S_{n/2} wr ℤ₂` / `S_{⌈n/2⌉} × S_{⌊n/2⌋}` for `n = d + 2`, and `𝔻_n` / `ℤ₂ × ℤ₂` for `n ≥ d + 3`) without requiring `2 ≤ d`.
- **Discrepancy**: A cyclic `d`-polytope cannot have `n > d + 1` distinct vertices when `d = 0` (`ℝ⁰ = {0}` has only one point) or `n > 2` vertices when `d = 1` (`P = [x_0, x_{n-1}]` has only two vertices). More precisely, using the paper's positive-matrix definition on the moment curve `x_i = momentCurve d i` (`IsPositiveMatrix x` holds for every `d, n`):
  - For `d = 0, n ≥ 2`: `P = {0}` has trivial automorphism group (`Subsingleton (CombAut P)`), whereas `S_1 ≀ ℤ₂` (`n = 2`, order `2`) and `𝔻_n` (`n ≥ 3`, order `2n ≥ 6`) are nontrivial (`d = 0, n = 1` holds trivially since `|CombAut {0}| = 1 = |S_1|`).
  - For `d = 1, n ≥ 4`: `P = convexHull {x_0, x_{n-1}}` is a `1`-simplex with `2` vertices, so `|CombAut P| ≤ 2 ≠ 4 = |ℤ₂ × ℤ₂|` (`d = 1, n = 2, 3` hold because `|S_2| = |S_2 × S_1| = 2`).
- **Formalized witnesses & scope**: `thm_cyclaut_zero_false` and `thm_cyclaut_one_false` in `LowDimErrata.lean`; `thm_cyclaut` in `CyclicClassification.lean` requires `2 ≤ d`.

### 11. `prop:convex autos even` (iv) fails at `d = 0, n ≥ 4` (Section 3, L431–437)

- **Source statement**: For even `d` and `n ≥ d + 3` with `Even (d / 2)`, `prop:convex autos even` part (iv) claims `C^d_n ≅ 𝔻_n`.
- **Discrepancy**: `d = 0` satisfies `Even 0` and `Even (0 / 2)`, yet every `(0 + 1) × n` matrix `[1; x]` consists solely of `1`s, so every `1 × 1` minor equals `1 > 0` and `posMatStab 0 n = ⊤ = S_n`. For `n = 3 = 0 + 3`, `S_3 ≅ 𝔻_3` happens to hold, whereas for all `n ≥ 4`, `|posMatStab 0 n| = n! > 2n = |𝔻_n|`, so `posMatStab 0 n ≇ 𝔻_n`.
- **Formalized witness & scope**: `prop_convex_autos_even_zero_false` in `LowDimErrata.lean`; part (iv) of `prop_convex_autos_even` in `EvenStabilizer.lean` requires `2 ≤ d`.
