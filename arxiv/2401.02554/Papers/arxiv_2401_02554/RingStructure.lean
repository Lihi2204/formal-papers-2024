module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmad Rather,
"A note on the eigenvalues of zero divisor graphs associated with commutative rings",
arXiv:2401.02554 (v2), https://arxiv.org/abs/2401.02554.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import PaperLib.Combinatorics.WeightedSpectrum.Equitable
public import PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph

/-!
# Structure of the Zero-Divisor Graph of `(ℤ/pℤ)[X] / ⟨X⁴⟩`

This module formalizes under standard Lean axioms the truncated polynomial quotient ring
`ModXPowFour p := (ZMod p)[X] ⧸ Ideal.span {X ^ 4}` and the structural combinatorics of its
Anderson–Livingston zero-divisor graph `SimpleGraph.zeroDivisorGraph (ModXPowFour p)` for prime `p`,
following Section 2 of Bilal Ahmad Rather, *"A note on the eigenvalues of zero divisor graphs
associated with commutative rings"*, arXiv:2401.02554v2:

1. **Coordinate linear equivalence and finite quotient arithmetic**: the `(ZMod p)`-linear
   equivalence `modXPowFourEquiv` identifying `(ZMod p)[X] ⧸ ⟨X ^ 4⟩` with `Fin 4 → ZMod p`,
   explicit product coordinate formulas, finiteness (`p ^ 4`), and characterizations of units and
   nonzero zero divisors (`p ^ 3 - 1 ≥ 7`).
2. **Vertex partition `(A, B, C)`**: pairwise-disjoint covering `Finset`s `zeroDivisorPartA`
   (`p - 1`), `zeroDivisorPartB` (`p ^ 2 - p`), and `zeroDivisorPartC` (`p ^ 3 - p ^ 2`).
3. **Adjacency, twin neighborhoods, degrees, edge count, and clique number**: cliques `A` and `B`,
   independent set `C`, dominating vertices `A`, non-adjacency between `B` and `C`, twin
   neighborhoods, degrees `(p ^ 3 - 2, p ^ 2 - 2, p - 1)`, `Δ = p ^ 3 - 2`, `δ = p - 1`,
   non-regularity, connectedness, edge count, and clique number `ω = p ^ 2 - 1`.
4. **Block-equitable adjacency matrix factorization and `p = 3` benchmark**: reindexing of the real
   adjacency matrix along `modXPowFourVertexBlockEquiv` onto `Matrix.blockEquitableMatrix`,
   together with concrete verification of the `p = 3` example.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2401_02554`:

* `ModXPowFour`, `modXPowFourEquiv`, `card_modXPowFour`, `isUnit_modXPowFour_iff`,
  `mem_nonZeroZeroDivisors_modXPowFour_iff`, `card_nonZeroZeroDivisors_modXPowFour`,
  `seven_le_card_nonZeroZeroDivisors_modXPowFour`.
* `zeroDivisorPartA`, `zeroDivisorPartB`, `zeroDivisorPartC`, `card_zeroDivisorPartA`,
  `card_zeroDivisorPartB`, `card_zeroDivisorPartC`, `disjoint_zeroDivisorPartA_partB`,
  `disjoint_zeroDivisorPartA_partC`, `disjoint_zeroDivisorPartB_partC`,
  `zeroDivisorPartA_union_partB_union_partC`.
* `isClique_zeroDivisorPartA`, `isClique_zeroDivisorPartB`, `isIndepSet_zeroDivisorPartC`,
  `adj_of_mem_zeroDivisorPartA`, `zeroDivisorGraph_modXPowFour_adj_iff`,
  `closedNeighbor_eq_univ_of_mem_partA`, `closedNeighbor_eq_of_mem_partB`,
  `neighborFinset_eq_partA_of_mem_partC`, `degree_of_mem_zeroDivisorPartA`,
  `degree_of_mem_zeroDivisorPartB`, `degree_of_mem_zeroDivisorPartC`,
  `maxDegree_zeroDivisorGraph_modXPowFour`, `minDegree_zeroDivisorGraph_modXPowFour`,
  `not_isRegular_zeroDivisorGraph_modXPowFour`, `connected_zeroDivisorGraph_modXPowFour`,
  `card_edgeFinset_zeroDivisorGraph_modXPowFour`,
  `two_mul_card_edgeFinset_zeroDivisorGraph_modXPowFour`,
  `seven_le_card_edgeFinset_zeroDivisorGraph_modXPowFour`,
  `isNClique_zeroDivisorPartA_union_partB`, `cliqueNum_zeroDivisorGraph_modXPowFour`.
* `modXPowFourBlockSizes`, `one_le_modXPowFourBlockSizes`, `modXPowFourIntraWeight`,
  `modXPowFourInterWeight`, `modXPowFourVertexBlockEquiv`,
  `reindex_adjMatrix_zeroDivisorGraph_modXPowFour`, `zeroDivisorGraph_modXPowFour_three_summary`,
  `counterexample_displayed_partB_partC_three`.

## Source correspondence

`Note_on_Adjacency_spectra_of_zero_divisor_graphs_April_2023.tex`
(arXiv:2401.02554v2):
* `\label{section 2}` (lines 75–99 & 548): `ModXPowFour`, `modXPowFourEquiv`,
  `mem_nonZeroZeroDivisors_modXPowFour_iff`, `card_nonZeroZeroDivisors_modXPowFour`,
  `zeroDivisorPartA`, `zeroDivisorPartB`, `zeroDivisorPartC`, `card_zeroDivisorPartA`,
  `card_zeroDivisorPartB`, `card_zeroDivisorPartC`, `zeroDivisorPartA_union_partB_union_partC`,
  `zeroDivisorGraph_modXPowFour_adj_iff`, `degree_of_mem_zeroDivisorPartA`,
  `degree_of_mem_zeroDivisorPartB`, `degree_of_mem_zeroDivisorPartC`,
  `card_edgeFinset_zeroDivisorGraph_modXPowFour`,
  `two_mul_card_edgeFinset_zeroDivisorGraph_modXPowFour`,
  `counterexample_displayed_partB_partC_three`.
* `\label{sizes of ABC for example}` & Remark 2.1 (lines 100–121):
  `isNClique_zeroDivisorPartA_union_partB`, `cliqueNum_zeroDivisorGraph_modXPowFour`,
  `zeroDivisorGraph_modXPowFour_three_summary`.
* `\label{adjacency matrix of R}` & `\label{matrix of example}` (lines 153–186, 265–272):
  `modXPowFourBlockSizes`, `modXPowFourIntraWeight`, `modXPowFourInterWeight`,
  `modXPowFourVertexBlockEquiv`, `reindex_adjMatrix_zeroDivisorGraph_modXPowFour`.

## Formalization Notes

* Display-set notation in Section 2 (arXiv:2401.02554v2, lines 81–82): the displayed set-builder
  expressions write `B = {lx^3 + lx^2 | ...}` and constrain `m` rather than `k` in `C`, whereas
  the counts `|B| = p(p - 1)` and `|C| = p(p^2 - p)` (line 84), product checks (lines 86–98), and
  `p = 3` list (lines 103–108) use independent coefficients with nonzero `x^2` coefficient in `B`
  and nonzero `x` coefficient in `C` (`counterexample_displayed_partB_partC_three`).
  `zeroDivisorPartB` and `zeroDivisorPartC` follow the intended partition used throughout the
  paper's proofs and counts.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2401_02554

/-! ### 1. Truncated Polynomial Quotient `(ZMod p)[X] ⧸ ⟨X⁴⟩` and Coordinate Equivalence -/

/-- The truncated polynomial quotient ring `(ℤ/pℤ)[X] / ⟨X⁴⟩`. -/
abbrev ModXPowFour (p : ℕ) : Type :=
  Polynomial (ZMod p) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 4}

private lemma mem_span_X_pow_four_iff {p : ℕ} {f : Polynomial (ZMod p)} :
    f ∈ Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 4} ↔ ∀ d < 4, f.coeff d = 0 := by
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]

/-- Canonical `(ZMod p)`-linear equivalence between `ModXPowFour p` and `Fin 4 → ZMod p` reading
off the polynomial coefficients of degrees `0, 1, 2, 3`. -/
noncomputable def modXPowFourEquiv (p : ℕ) : ModXPowFour p ≃ₗ[ZMod p] (Fin 4 → ZMod p) where
  toFun r := Quotient.liftOn' r (fun f (i : Fin 4) ↦ f.coeff i.1) fun f g hfg ↦ funext fun i ↦ by
    have hsub := mem_span_X_pow_four_iff.mp ((Submodule.quotientRel_def _).mp hfg) i.1 i.2
    rwa [Polynomial.coeff_sub, sub_eq_zero] at hsub
  map_add' r s := Quotient.inductionOn₂' r s fun f g ↦ funext fun i ↦
    Polynomial.coeff_add f g i.1
  map_smul' c r := Quotient.inductionOn' r fun f ↦ funext fun i ↦
    AddMonoidAlgebra.coeff_smul_apply c f i.1
  invFun c := Ideal.Quotient.mk _ (∑ i : Fin 4, Polynomial.monomial i.1 (c i))
  left_inv r := Quotient.inductionOn' r fun f ↦ by
    change Ideal.Quotient.mk _ (∑ i : Fin 4, Polynomial.monomial i.1 (f.coeff i.1)) =
      Ideal.Quotient.mk _ f
    rw [Ideal.Quotient.eq, mem_span_X_pow_four_iff]; intro d hd
    rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
    have hsum : (∑ i : Fin 4, (Polynomial.monomial i.1 (f.coeff i.1)).coeff d) = f.coeff d := by
      simp only [Polynomial.coeff_monomial]; rw [Finset.sum_eq_single (⟨d, hd⟩ : Fin 4)]
      · simp
      · intro b _ hb; have hne : b.1 ≠ d := fun h ↦ hb (Fin.ext h); simp [hne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hsum, sub_self]
  right_inv c := funext fun j ↦ by
    change (∑ i : Fin 4, Polynomial.monomial i.1 (c i)).coeff j.1 = c j
    rw [Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Fin.val_ne_of_ne hb]
    · exact fun h ↦ absurd (Finset.mem_univ j) h

@[simp, grind =] theorem modXPowFourEquiv_mk {p : ℕ} (f : Polynomial (ZMod p)) (i : Fin 4) :
    modXPowFourEquiv p
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 4}) f) i =
      f.coeff i.1 := rfl

@[simp, grind =] theorem modXPowFourEquiv_symm_apply {p : ℕ} (c : Fin 4 → ZMod p) :
    (modXPowFourEquiv p).symm c =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ 4})
        (∑ i : Fin 4, Polynomial.monomial i.1 (c i)) := rfl

/-- `modXPowFourEquiv` sends `0` to `0`. -/
theorem modXPowFourEquiv_zero (p : ℕ) : modXPowFourEquiv p 0 = 0 := map_zero (modXPowFourEquiv p)

@[simp, grind =] theorem modXPowFourEquiv_one (p : ℕ) (i : Fin 4) :
    modXPowFourEquiv p 1 i = if i = 0 then 1 else 0 := by
  change modXPowFourEquiv p (Ideal.Quotient.mk _ 1) i = _
  rw [modXPowFourEquiv_mk, Polynomial.coeff_one]
  by_cases hi : i = 0
  · subst hi; simp
  · have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hi, hi0]

/-- Coordinate extensionality for `ModXPowFour p`. -/
theorem modXPowFour_ext {p : ℕ} {r s : ModXPowFour p}
    (h0 : modXPowFourEquiv p r 0 = modXPowFourEquiv p s 0)
    (h1 : modXPowFourEquiv p r 1 = modXPowFourEquiv p s 1)
    (h2 : modXPowFourEquiv p r 2 = modXPowFourEquiv p s 2)
    (h3 : modXPowFourEquiv p r 3 = modXPowFourEquiv p s 3) : r = s := by
  apply (modXPowFourEquiv p).injective; funext i; fin_cases i; exacts [h0, h1, h2, h3]

@[simp, grind =] theorem modXPowFourEquiv_mul_zero {p : ℕ} (r s : ModXPowFour p) :
    modXPowFourEquiv p (r * s) 0 = modXPowFourEquiv p r 0 * modXPowFourEquiv p s 0 :=
  Quotient.inductionOn₂' r s fun f g ↦ Polynomial.mul_coeff_zero f g

@[simp, grind =] theorem modXPowFourEquiv_mul_one {p : ℕ} (r s : ModXPowFour p) :
    modXPowFourEquiv p (r * s) 1 =
      modXPowFourEquiv p r 0 * modXPowFourEquiv p s 1 +
        modXPowFourEquiv p r 1 * modXPowFourEquiv p s 0 :=
  Quotient.inductionOn₂' r s fun f g ↦ by
    change (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]

@[simp, grind =] theorem modXPowFourEquiv_mul_two {p : ℕ} (r s : ModXPowFour p) :
    modXPowFourEquiv p (r * s) 2 =
      modXPowFourEquiv p r 0 * modXPowFourEquiv p s 2 +
        modXPowFourEquiv p r 1 * modXPowFourEquiv p s 1 +
        modXPowFourEquiv p r 2 * modXPowFourEquiv p s 0 :=
  Quotient.inductionOn₂' r s fun f g ↦ by
    change (f * g).coeff 2 = f.coeff 0 * g.coeff 2 + f.coeff 1 * g.coeff 1 + f.coeff 2 * g.coeff 0
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

@[simp, grind =] theorem modXPowFourEquiv_mul_three {p : ℕ} (r s : ModXPowFour p) :
    modXPowFourEquiv p (r * s) 3 =
      modXPowFourEquiv p r 0 * modXPowFourEquiv p s 3 +
        modXPowFourEquiv p r 1 * modXPowFourEquiv p s 2 +
        modXPowFourEquiv p r 2 * modXPowFourEquiv p s 1 +
        modXPowFourEquiv p r 3 * modXPowFourEquiv p s 0 :=
  Quotient.inductionOn₂' r s fun f g ↦ by
    change (f * g).coeff 3 =
      f.coeff 0 * g.coeff 3 + f.coeff 1 * g.coeff 2 + f.coeff 2 * g.coeff 1 + f.coeff 3 * g.coeff 0
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

/-- Decidable equality on `ModXPowFour p` transported along `modXPowFourEquiv`. -/
noncomputable scoped instance instDecidableEqModXPowFour (p : ℕ) : DecidableEq (ModXPowFour p) :=
  (modXPowFourEquiv p).injective.decidableEq

/-- Finite type structure on `ModXPowFour p` for nonzero `p`. -/
noncomputable scoped instance instFintypeModXPowFour (p : ℕ) [NeZero p] : Fintype (ModXPowFour p) :=
  Fintype.ofEquiv (Fin 4 → ZMod p) (modXPowFourEquiv p).symm.toEquiv

/-- For nonzero `p`, the quotient ring `ModXPowFour p` has cardinality `p ^ 4`. -/
theorem card_modXPowFour (p : ℕ) [NeZero p] : Fintype.card (ModXPowFour p) = p ^ 4 := by
  rw [Fintype.card_congr (modXPowFourEquiv p).toEquiv, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]

/-! ### 2. Units, Nonzero Zero Divisors, and the Vertex Partition `(A, B, C)` -/

private lemma card_subtype_ne_zero (α : Type*) [Fintype α] [DecidableEq α] [Zero α] :
    Fintype.card {x : α // x ≠ 0} = Fintype.card α - 1 := by
  have h1 : Fintype.card {x : α // x = 0} = 1 := Fintype.card_unique
  rw [← h1, ← Fintype.card_subtype_compl]

private lemma exists_add_two_of_prime (p : ℕ) [Fact p.Prime] :
    ∃ q : ℕ, p = q + 2 ∧ p - 1 = q + 1 ∧ p ^ 2 - p = q ^ 2 + 3 * q + 2 ∧
      p ^ 3 - p ^ 2 = q ^ 3 + 5 * q ^ 2 + 8 * q + 4 ∧ p ^ 2 - 1 = q ^ 2 + 4 * q + 3 ∧
      p ^ 2 - 2 = q ^ 2 + 4 * q + 2 ∧ p ^ 3 - 2 = q ^ 3 + 6 * q ^ 2 + 12 * q + 6 ∧
      3 * p ^ 3 - p ^ 2 - 2 * p - 2 = 3 * q ^ 3 + 17 * q ^ 2 + 30 * q + 14 := by
  have hp : p = p - 2 + 2 := by have := (Fact.out : p.Prime).two_le; omega
  set q := p - 2
  refine ⟨q, hp, by omega, by rw [hp]; exact Nat.sub_eq_of_eq_add (by ring),
    by rw [hp]; exact Nat.sub_eq_of_eq_add (by ring),
    by rw [hp]; exact Nat.sub_eq_of_eq_add (by ring),
    by rw [hp]; exact Nat.sub_eq_of_eq_add (by ring),
    by rw [hp]; exact Nat.sub_eq_of_eq_add (by ring), ?_⟩
  have ha : 3 * (q + 2) ^ 3 - (q + 2) ^ 2 = 3 * q ^ 3 + 17 * q ^ 2 + 32 * q + 20 :=
    Nat.sub_eq_of_eq_add (by ring)
  rw [hp, ha]; omega

private lemma mul_neg_inv_mul_add {F : Type*} [Field F] {a : F} (ha : a ≠ 0) (b : F) :
    a * (-a⁻¹ * b) + b = 0 := by
  calc a * (-a⁻¹ * b) + b = -(a * a⁻¹) * b + b := by ring
    _ = 0 := by rw [mul_inv_cancel₀ ha]; ring

/-- Over a prime modulus `p`, `r : ModXPowFour p` is a unit iff `modXPowFourEquiv p r 0 ≠ 0`. -/
theorem isUnit_modXPowFour_iff {p : ℕ} [Fact p.Prime] {r : ModXPowFour p} :
    IsUnit r ↔ modXPowFourEquiv p r 0 ≠ 0 := by
  refine ⟨?_, fun hc0 ↦ ?_⟩
  · rintro ⟨u, rfl⟩ h0
    have h1 : modXPowFourEquiv p ((u : ModXPowFour p) * ↑u⁻¹) 0 = 1 := by rw [Units.mul_inv]; simp
    rw [modXPowFourEquiv_mul_zero, h0, zero_mul] at h1; exact zero_ne_one h1
  · let c := modXPowFourEquiv p r
    let d0 : ZMod p := (c 0)⁻¹; let d1 : ZMod p := -(c 0)⁻¹ * (c 1 * d0)
    let d2 : ZMod p := -(c 0)⁻¹ * (c 1 * d1 + c 2 * d0)
    let d3 : ZMod p := -(c 0)⁻¹ * (c 1 * d2 + c 2 * d1 + c 3 * d0)
    let s : ModXPowFour p := (modXPowFourEquiv p).symm ![d0, d1, d2, d3]
    have hs : ∀ i, modXPowFourEquiv p s i = (![d0, d1, d2, d3] : Fin 4 → ZMod p) i :=
      congrFun ((modXPowFourEquiv p).apply_symm_apply _)
    have hne : (2 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ 0 := by decide
    refine IsUnit.of_mul_eq_one s (modXPowFour_ext ?_ ?_ ?_ ?_)
    · rw [modXPowFourEquiv_mul_zero, hs 0, modXPowFourEquiv_one]
      simpa [c, d0] using mul_inv_cancel₀ hc0
    · rw [modXPowFourEquiv_mul_one, hs 1, hs 0, modXPowFourEquiv_one]
      simpa [d1] using mul_neg_inv_mul_add hc0 (c 1 * d0)
    · rw [modXPowFourEquiv_mul_two, hs 2, hs 1, hs 0, modXPowFourEquiv_one]
      simpa [hne.1, d2, add_assoc] using mul_neg_inv_mul_add hc0 (c 1 * d1 + c 2 * d0)
    · rw [modXPowFourEquiv_mul_three, hs 3, hs 2, hs 1, hs 0, modXPowFourEquiv_one]
      simpa [hne.2, d3, add_assoc] using mul_neg_inv_mul_add hc0 (c 1 * d2 + c 2 * d1 + c 3 * d0)

/-- Over a prime modulus `p`, `r : ModXPowFour p` is a nonzero zero divisor iff its constant
coefficient vanishes and at least one of its degree-`1, 2, 3` coefficients is nonzero. -/
theorem mem_nonZeroZeroDivisors_modXPowFour_iff {p : ℕ} [Fact p.Prime] {r : ModXPowFour p} :
    r ∈ Ring.nonZeroZeroDivisors (ModXPowFour p) ↔
      modXPowFourEquiv p r 0 = 0 ∧
        (modXPowFourEquiv p r 1 ≠ 0 ∨ modXPowFourEquiv p r 2 ≠ 0 ∨
          modXPowFourEquiv p r 3 ≠ 0) := by
  rw [Ring.mem_nonZeroZeroDivisors_iff_mem_zeroDivisors]
  refine ⟨fun ⟨hr0, hzd⟩ ↦ ?_, fun ⟨hc0, hne⟩ ↦ ?_⟩
  · have hc0 : modXPowFourEquiv p r 0 = 0 := by
      by_contra hne; exact Ring.not_isUnit_of_mem_zeroDivisors hzd (isUnit_modXPowFour_iff.mpr hne)
    refine ⟨hc0, ?_⟩; by_contra! hall
    exact hr0 (modXPowFour_ext (by simp [hc0]) (by simp [hall.1])
      (by simp [hall.2.1]) (by simp [hall.2.2]))
  · have hr0 : r ≠ 0 := by rintro rfl; simp at hne
    let s : ModXPowFour p := (modXPowFourEquiv p).symm ![0, 0, 0, 1]
    have hs : ∀ i, modXPowFourEquiv p s i = (![0, 0, 0, 1] : Fin 4 → ZMod p) i :=
      congrFun ((modXPowFourEquiv p).apply_symm_apply _)
    have hs0 : s ≠ 0 := fun h ↦ one_ne_zero ((hs 3).symm.trans (by rw [h]; simp))
    exact ⟨hr0, Ring.mem_zeroDivisors_iff.mpr ⟨s, hs0, modXPowFour_ext (by simp [hs 0, hc0])
      (by simp [hs 0, hs 1, hc0]) (by simp [hs 0, hs 1, hs 2, hc0])
      (by simp [hs 0, hs 1, hs 2, hs 3, hc0])⟩⟩

private noncomputable def nonZeroZeroDivisorsEquiv (p : ℕ) [Fact p.Prime] :
    Ring.nonZeroZeroDivisors (ModXPowFour p) ≃ {c : Fin 3 → ZMod p // c ≠ 0} where
  toFun u := ⟨fun i ↦ modXPowFourEquiv p u.1 i.succ, fun h ↦ by
    rcases (mem_nonZeroZeroDivisors_modXPowFour_iff.mp u.2).2 with h1 | h2 | h3
    exacts [h1 (congrFun h 0), h2 (congrFun h 1), h3 (congrFun h 2)]⟩
  invFun c := ⟨(modXPowFourEquiv p).symm ![0, c.1 0, c.1 1, c.1 2], by
    rw [mem_nonZeroZeroDivisors_modXPowFour_iff, (modXPowFourEquiv p).apply_symm_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, true_and]
    by_contra! hall; apply c.2; funext i; fin_cases i; exacts [hall.1, hall.2.1, hall.2.2]⟩
  left_inv u := by
    ext1; apply (modXPowFourEquiv p).injective; rw [(modXPowFourEquiv p).apply_symm_apply]
    have hc0 := (mem_nonZeroZeroDivisors_modXPowFour_iff.mp u.2).1
    funext i; fin_cases i <;> simp [hc0]
  right_inv c := by
    ext i; dsimp only; rw [(modXPowFourEquiv p).apply_symm_apply]; fin_cases i <;> rfl

/-- Finite type structure on `Ring.nonZeroZeroDivisors (ModXPowFour p)` for prime `p`. -/
noncomputable scoped instance instFintypeNonZeroZeroDivisorsModXPowFour (p : ℕ) [Fact p.Prime] :
    Fintype (Ring.nonZeroZeroDivisors (ModXPowFour p)) := Fintype.ofFinite _

/-- For prime `p`, `ModXPowFour p` has `p ^ 3 - 1` nonzero zero divisors. -/
theorem card_nonZeroZeroDivisors_modXPowFour (p : ℕ) [Fact p.Prime] :
    Fintype.card (Ring.nonZeroZeroDivisors (ModXPowFour p)) = p ^ 3 - 1 := by
  rw [Fintype.card_congr (nonZeroZeroDivisorsEquiv p), card_subtype_ne_zero, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

/-- For every prime `p`, `ModXPowFour p` has at least `7` nonzero zero divisors. -/
theorem seven_le_card_nonZeroZeroDivisors_modXPowFour (p : ℕ) [Fact p.Prime] :
    7 ≤ Fintype.card (Ring.nonZeroZeroDivisors (ModXPowFour p)) := by
  rw [card_nonZeroZeroDivisors_modXPowFour]
  have hp8 : 8 ≤ p ^ 3 := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le 3; omega

/-- Nontriviality of `Ring.nonZeroZeroDivisors (ModXPowFour p)` for prime `p`. -/
scoped instance instNontrivialNonZeroZeroDivisorsModXPowFour (p : ℕ) [Fact p.Prime] :
    Nontrivial (Ring.nonZeroZeroDivisors (ModXPowFour p)) :=
  have h := seven_le_card_nonZeroZeroDivisors_modXPowFour p
  Fintype.one_lt_card_iff_nontrivial.mp (by omega)

/-- Nonemptiness of `Ring.nonZeroZeroDivisors (ModXPowFour p)` for prime `p`. -/
scoped instance instNonemptyNonZeroZeroDivisorsModXPowFour (p : ℕ) [Fact p.Prime] :
    Nonempty (Ring.nonZeroZeroDivisors (ModXPowFour p)) := inferInstance

/-- Part `A = {k X³ | k ≠ 0}` of the vertex partition of `Z*(ModXPowFour p)`. -/
noncomputable def zeroDivisorPartA (p : ℕ) [Fact p.Prime] :
    Finset (Ring.nonZeroZeroDivisors (ModXPowFour p)) :=
  Finset.univ.filter fun u ↦ modXPowFourEquiv p u.1 0 = 0 ∧ modXPowFourEquiv p u.1 1 = 0 ∧
    modXPowFourEquiv p u.1 2 = 0 ∧ modXPowFourEquiv p u.1 3 ≠ 0
theorem zeroDivisorPartA_def (p : ℕ) [Fact p.Prime] :
    zeroDivisorPartA p = Finset.univ.filter fun u ↦ modXPowFourEquiv p u.1 0 = 0 ∧
      modXPowFourEquiv p u.1 1 = 0 ∧ modXPowFourEquiv p u.1 2 = 0 ∧
      modXPowFourEquiv p u.1 3 ≠ 0 := rfl
@[simp, grind =] theorem mem_zeroDivisorPartA_iff {p : ℕ} [Fact p.Prime]
    {u : Ring.nonZeroZeroDivisors (ModXPowFour p)} :
    u ∈ zeroDivisorPartA p ↔ modXPowFourEquiv p u.1 0 = 0 ∧ modXPowFourEquiv p u.1 1 = 0 ∧
      modXPowFourEquiv p u.1 2 = 0 ∧ modXPowFourEquiv p u.1 3 ≠ 0 := by simp [zeroDivisorPartA_def]

/-- Part `B = {l X³ + k X² | k ≠ 0}` of the vertex partition of `Z*(ModXPowFour p)`. -/
noncomputable def zeroDivisorPartB (p : ℕ) [Fact p.Prime] :
    Finset (Ring.nonZeroZeroDivisors (ModXPowFour p)) :=
  Finset.univ.filter fun u ↦
    modXPowFourEquiv p u.1 0 = 0 ∧ modXPowFourEquiv p u.1 1 = 0 ∧ modXPowFourEquiv p u.1 2 ≠ 0
theorem zeroDivisorPartB_def (p : ℕ) [Fact p.Prime] :
    zeroDivisorPartB p = Finset.univ.filter fun u ↦ modXPowFourEquiv p u.1 0 = 0 ∧
      modXPowFourEquiv p u.1 1 = 0 ∧ modXPowFourEquiv p u.1 2 ≠ 0 := rfl
@[simp, grind =] theorem mem_zeroDivisorPartB_iff {p : ℕ} [Fact p.Prime]
    {u : Ring.nonZeroZeroDivisors (ModXPowFour p)} :
    u ∈ zeroDivisorPartB p ↔ modXPowFourEquiv p u.1 0 = 0 ∧ modXPowFourEquiv p u.1 1 = 0 ∧
      modXPowFourEquiv p u.1 2 ≠ 0 := by simp [zeroDivisorPartB_def]

/-- Part `C = {m X³ + l X² + k X | k ≠ 0}` of the vertex partition of `Z*(ModXPowFour p)`. -/
noncomputable def zeroDivisorPartC (p : ℕ) [Fact p.Prime] :
    Finset (Ring.nonZeroZeroDivisors (ModXPowFour p)) :=
  Finset.univ.filter fun u ↦ modXPowFourEquiv p u.1 0 = 0 ∧ modXPowFourEquiv p u.1 1 ≠ 0
theorem zeroDivisorPartC_def (p : ℕ) [Fact p.Prime] :
    zeroDivisorPartC p = Finset.univ.filter fun u ↦
      modXPowFourEquiv p u.1 0 = 0 ∧ modXPowFourEquiv p u.1 1 ≠ 0 := rfl
@[simp, grind =] theorem mem_zeroDivisorPartC_iff {p : ℕ} [Fact p.Prime]
    {u : Ring.nonZeroZeroDivisors (ModXPowFour p)} :
    u ∈ zeroDivisorPartC p ↔ modXPowFourEquiv p u.1 0 = 0 ∧ modXPowFourEquiv p u.1 1 ≠ 0 := by
  simp [zeroDivisorPartC_def]

private noncomputable def partAEquivUnits (p : ℕ) [Fact p.Prime] :
    zeroDivisorPartA p ≃ {k : ZMod p // k ≠ 0} where
  toFun u := ⟨modXPowFourEquiv p u.1.1 3, (mem_zeroDivisorPartA_iff.mp u.2).2.2.2⟩
  invFun k := ⟨⟨(modXPowFourEquiv p).symm ![0, 0, 0, k.1], by
    rw [mem_nonZeroZeroDivisors_modXPowFour_iff, (modXPowFourEquiv p).apply_symm_apply]
    simp [k.2]⟩, by
    rw [mem_zeroDivisorPartA_iff, (modXPowFourEquiv p).apply_symm_apply]; simp [k.2]⟩
  left_inv u := by
    ext1; ext1; apply (modXPowFourEquiv p).injective; rw [(modXPowFourEquiv p).apply_symm_apply]
    obtain ⟨h0, h1, h2, _⟩ := mem_zeroDivisorPartA_iff.mp u.2
    funext i; fin_cases i <;> simp [h0, h1, h2]
  right_inv k := by ext1; dsimp only; rw [(modXPowFourEquiv p).apply_symm_apply]; rfl

private noncomputable def partBEquivProd (p : ℕ) [Fact p.Prime] :
    zeroDivisorPartB p ≃ {k : ZMod p // k ≠ 0} × ZMod p where
  toFun u := (⟨modXPowFourEquiv p u.1.1 2, (mem_zeroDivisorPartB_iff.mp u.2).2.2⟩,
    modXPowFourEquiv p u.1.1 3)
  invFun kl := ⟨⟨(modXPowFourEquiv p).symm ![0, 0, kl.1.1, kl.2], by
    rw [mem_nonZeroZeroDivisors_modXPowFour_iff, (modXPowFourEquiv p).apply_symm_apply]
    simp [kl.1.2]⟩, by
    rw [mem_zeroDivisorPartB_iff, (modXPowFourEquiv p).apply_symm_apply]; simp [kl.1.2]⟩
  left_inv u := by
    ext1; ext1; apply (modXPowFourEquiv p).injective; rw [(modXPowFourEquiv p).apply_symm_apply]
    obtain ⟨h0, h1, _⟩ := mem_zeroDivisorPartB_iff.mp u.2; funext i; fin_cases i <;> simp [h0, h1]
  right_inv kl := by ext <;> (dsimp only; rw [(modXPowFourEquiv p).apply_symm_apply]; rfl)

private noncomputable def partCEquivProd (p : ℕ) [Fact p.Prime] :
    zeroDivisorPartC p ≃ {k : ZMod p // k ≠ 0} × ZMod p × ZMod p where
  toFun u := (⟨modXPowFourEquiv p u.1.1 1, (mem_zeroDivisorPartC_iff.mp u.2).2⟩,
    modXPowFourEquiv p u.1.1 2, modXPowFourEquiv p u.1.1 3)
  invFun klm := ⟨⟨(modXPowFourEquiv p).symm ![0, klm.1.1, klm.2.1, klm.2.2], by
    rw [mem_nonZeroZeroDivisors_modXPowFour_iff, (modXPowFourEquiv p).apply_symm_apply]
    simp [klm.1.2]⟩, by
    rw [mem_zeroDivisorPartC_iff, (modXPowFourEquiv p).apply_symm_apply]; simp [klm.1.2]⟩
  left_inv u := by
    ext1; ext1; apply (modXPowFourEquiv p).injective; rw [(modXPowFourEquiv p).apply_symm_apply]
    obtain ⟨h0, _⟩ := mem_zeroDivisorPartC_iff.mp u.2; funext i; fin_cases i <;> simp [h0]
  right_inv klm := by ext <;> (dsimp only; rw [(modXPowFourEquiv p).apply_symm_apply]; rfl)

/-- Cardinality of `zeroDivisorPartA p` is `p - 1`. -/
theorem card_zeroDivisorPartA (p : ℕ) [Fact p.Prime] : #(zeroDivisorPartA p) = p - 1 := by
  rw [← Fintype.card_coe, Fintype.card_congr (partAEquivUnits p), card_subtype_ne_zero, ZMod.card]

/-- Cardinality of `zeroDivisorPartB p` is `p ^ 2 - p`. -/
theorem card_zeroDivisorPartB (p : ℕ) [Fact p.Prime] : #(zeroDivisorPartB p) = p ^ 2 - p := by
  rw [← Fintype.card_coe, Fintype.card_congr (partBEquivProd p), Fintype.card_prod,
    card_subtype_ne_zero, ZMod.card]
  obtain ⟨q, hp, h1, h2, -⟩ := exists_add_two_of_prime p; rw [h2, h1, hp]; ring

/-- Cardinality of `zeroDivisorPartC p` is `p ^ 3 - p ^ 2`. -/
theorem card_zeroDivisorPartC (p : ℕ) [Fact p.Prime] : #(zeroDivisorPartC p) = p ^ 3 - p ^ 2 := by
  rw [← Fintype.card_coe, Fintype.card_congr (partCEquivProd p), Fintype.card_prod,
    Fintype.card_prod, card_subtype_ne_zero, ZMod.card]
  obtain ⟨q, hp, h1, -, h3, -⟩ := exists_add_two_of_prime p; rw [h3, h1, hp]; ring

/-- Parts `A` and `B` of `Z*(ModXPowFour p)` are disjoint. -/
theorem disjoint_zeroDivisorPartA_partB (p : ℕ) [Fact p.Prime] :
    Disjoint (zeroDivisorPartA p) (zeroDivisorPartB p) :=
  Finset.disjoint_left.mpr fun _ huA huB ↦
    (mem_zeroDivisorPartB_iff.mp huB).2.2 (mem_zeroDivisorPartA_iff.mp huA).2.2.1

/-- Parts `A` and `C` of `Z*(ModXPowFour p)` are disjoint. -/
theorem disjoint_zeroDivisorPartA_partC (p : ℕ) [Fact p.Prime] :
    Disjoint (zeroDivisorPartA p) (zeroDivisorPartC p) :=
  Finset.disjoint_left.mpr fun _ huA huC ↦
    (mem_zeroDivisorPartC_iff.mp huC).2 (mem_zeroDivisorPartA_iff.mp huA).2.1

/-- Parts `B` and `C` of `Z*(ModXPowFour p)` are disjoint. -/
theorem disjoint_zeroDivisorPartB_partC (p : ℕ) [Fact p.Prime] :
    Disjoint (zeroDivisorPartB p) (zeroDivisorPartC p) :=
  Finset.disjoint_left.mpr fun _ huB huC ↦
    (mem_zeroDivisorPartC_iff.mp huC).2 (mem_zeroDivisorPartB_iff.mp huB).2.1

/-- Parts `A`, `B`, and `C` partition `Ring.nonZeroZeroDivisors (ModXPowFour p)`. -/
theorem zeroDivisorPartA_union_partB_union_partC (p : ℕ) [Fact p.Prime] :
    zeroDivisorPartA p ∪ zeroDivisorPartB p ∪ zeroDivisorPartC p = Finset.univ := by
  ext u; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  obtain ⟨hc0, hne⟩ := mem_nonZeroZeroDivisors_modXPowFour_iff.mp u.2
  by_cases hc1 : modXPowFourEquiv p u.1 1 = 0
  · by_cases hc2 : modXPowFourEquiv p u.1 2 = 0
    · rcases hne with h1 | h2 | hc3
      exacts [absurd hc1 h1, absurd hc2 h2,
        Or.inl (Or.inl (mem_zeroDivisorPartA_iff.mpr ⟨hc0, hc1, hc2, hc3⟩))]
    · exact Or.inl (Or.inr (mem_zeroDivisorPartB_iff.mpr ⟨hc0, hc1, hc2⟩))
  · exact Or.inr (mem_zeroDivisorPartC_iff.mpr ⟨hc0, hc1⟩)

private lemma mem_partA_or_partB_or_partC {p : ℕ} [Fact p.Prime]
    (u : Ring.nonZeroZeroDivisors (ModXPowFour p)) :
    u ∈ zeroDivisorPartA p ∨ u ∈ zeroDivisorPartB p ∨ u ∈ zeroDivisorPartC p := by
  have hu : u ∈ zeroDivisorPartA p ∪ zeroDivisorPartB p ∪ zeroDivisorPartC p := by
    rw [zeroDivisorPartA_union_partB_union_partC]; exact Finset.mem_univ u
  simpa only [Finset.mem_union, or_assoc] using hu

/-- Any nonzero zero divisor outside `A` and `B` belongs to `zeroDivisorPartC p`. -/
theorem mem_zeroDivisorPartC_of_notMem_partA_of_notMem_partB {p : ℕ} [Fact p.Prime]
    {u : Ring.nonZeroZeroDivisors (ModXPowFour p)}
    (huA : u ∉ zeroDivisorPartA p) (huB : u ∉ zeroDivisorPartB p) :
    u ∈ zeroDivisorPartC p :=
  (mem_partA_or_partB_or_partC u).resolve_left huA |>.resolve_left huB

/-! ### 3. Adjacency, Twin Neighborhoods, Degrees, Edge Count, and Clique Number -/

/-- Every vertex in `zeroDivisorPartA p` is a dominating vertex in `Γ(ModXPowFour p)`. -/
theorem adj_of_mem_zeroDivisorPartA {p : ℕ} [Fact p.Prime]
    {u v : Ring.nonZeroZeroDivisors (ModXPowFour p)}
    (hu : u ∈ zeroDivisorPartA p) (huv : u ≠ v) :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).Adj u v := by
  obtain ⟨hu0, hu1, hu2, _⟩ := mem_zeroDivisorPartA_iff.mp hu
  have hv0 := (mem_nonZeroZeroDivisors_modXPowFour_iff.mp v.2).1
  exact SimpleGraph.zeroDivisorGraph_adj.mpr ⟨huv, modXPowFour_ext (by simp [hu0])
    (by simp [hu0, hu1]) (by simp [hu0, hu1, hu2]) (by simp [hu0, hu1, hu2, hv0])⟩

/-- Part `A` forms a clique in `SimpleGraph.zeroDivisorGraph (ModXPowFour p)`. -/
theorem isClique_zeroDivisorPartA (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).IsClique
      (zeroDivisorPartA p : Set (Ring.nonZeroZeroDivisors (ModXPowFour p))) :=
  fun _ hu _ _ huv ↦ adj_of_mem_zeroDivisorPartA hu huv

/-- Part `B` forms a clique in `SimpleGraph.zeroDivisorGraph (ModXPowFour p)`. -/
theorem isClique_zeroDivisorPartB (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).IsClique
      (zeroDivisorPartB p : Set (Ring.nonZeroZeroDivisors (ModXPowFour p))) := by
  intro u hu v hv huv; obtain ⟨hu0, hu1, _⟩ := mem_zeroDivisorPartB_iff.mp hu
  obtain ⟨hv0, hv1, _⟩ := mem_zeroDivisorPartB_iff.mp hv
  exact SimpleGraph.zeroDivisorGraph_adj.mpr ⟨huv, modXPowFour_ext (by simp [hu0])
    (by simp [hu0, hu1]) (by simp [hu0, hu1, hv0]) (by simp [hu0, hu1, hv0, hv1])⟩

/-- Part `C` forms an independent set in `SimpleGraph.zeroDivisorGraph (ModXPowFour p)`. -/
theorem isIndepSet_zeroDivisorPartC (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).IsIndepSet
      (zeroDivisorPartC p : Set (Ring.nonZeroZeroDivisors (ModXPowFour p))) := by
  intro u hu v hv _ hadj; obtain ⟨hu0, hu1⟩ := mem_zeroDivisorPartC_iff.mp hu
  obtain ⟨hv0, hv1⟩ := mem_zeroDivisorPartC_iff.mp hv
  have h2 : modXPowFourEquiv p (u.1 * v.1) 2 = 0 := by
    rw [(SimpleGraph.zeroDivisorGraph_adj.mp hadj).2]; simp
  rw [modXPowFourEquiv_mul_two, hu0, hv0, zero_mul, mul_zero, zero_add, add_zero] at h2
  exact mul_ne_zero hu1 hv1 h2

/-- Every vertex of `zeroDivisorPartA p` is adjacent to every vertex of `zeroDivisorPartB p`. -/
theorem adj_of_mem_zeroDivisorPartA_of_mem_partB {p : ℕ} [Fact p.Prime]
    {u v : Ring.nonZeroZeroDivisors (ModXPowFour p)}
    (hu : u ∈ zeroDivisorPartA p) (hv : v ∈ zeroDivisorPartB p) :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).Adj u v :=
  adj_of_mem_zeroDivisorPartA hu fun h ↦
    Finset.disjoint_left.mp (disjoint_zeroDivisorPartA_partB p) hu (h ▸ hv)

/-- Every vertex of `zeroDivisorPartA p` is adjacent to every vertex of `zeroDivisorPartC p`. -/
theorem adj_of_mem_zeroDivisorPartA_of_mem_partC {p : ℕ} [Fact p.Prime]
    {u w : Ring.nonZeroZeroDivisors (ModXPowFour p)}
    (hu : u ∈ zeroDivisorPartA p) (hw : w ∈ zeroDivisorPartC p) :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).Adj u w :=
  adj_of_mem_zeroDivisorPartA hu fun h ↦
    Finset.disjoint_left.mp (disjoint_zeroDivisorPartA_partC p) hu (h ▸ hw)

/-- No vertex of `zeroDivisorPartB p` is adjacent to any vertex of `zeroDivisorPartC p`. -/
theorem not_adj_of_mem_zeroDivisorPartB_of_mem_partC {p : ℕ} [Fact p.Prime]
    {v w : Ring.nonZeroZeroDivisors (ModXPowFour p)}
    (hv : v ∈ zeroDivisorPartB p) (hw : w ∈ zeroDivisorPartC p) :
    ¬ (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).Adj v w := by
  intro hadj; obtain ⟨hv0, hv1, hv2⟩ := mem_zeroDivisorPartB_iff.mp hv
  obtain ⟨hw0, hw1⟩ := mem_zeroDivisorPartC_iff.mp hw
  have h3 : modXPowFourEquiv p (v.1 * w.1) 3 = 0 := by
    rw [(SimpleGraph.zeroDivisorGraph_adj.mp hadj).2]; simp
  rw [modXPowFourEquiv_mul_three, hv0, hv1, hw0] at h3
  simp only [zero_mul, mul_zero, add_zero, zero_add] at h3; exact mul_ne_zero hv2 hw1 h3

/-- Distinct vertices `u ≠ v` in `SimpleGraph.zeroDivisorGraph (ModXPowFour p)` are adjacent iff at
least one lies in `zeroDivisorPartA p` or both lie in `zeroDivisorPartB p`. -/
theorem zeroDivisorGraph_modXPowFour_adj_iff {p : ℕ} [Fact p.Prime]
    {u v : Ring.nonZeroZeroDivisors (ModXPowFour p)} (huv : u ≠ v) :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).Adj u v ↔
      u ∈ zeroDivisorPartA p ∨ v ∈ zeroDivisorPartA p ∨
        (u ∈ zeroDivisorPartB p ∧ v ∈ zeroDivisorPartB p) := by
  refine ⟨fun hadj ↦ ?_, ?_⟩
  · rcases mem_partA_or_partB_or_partC u with huA | huB | huC
    · exact Or.inl huA
    · rcases mem_partA_or_partB_or_partC v with hvA | hvB | hvC
      exacts [Or.inr (Or.inl hvA), Or.inr (Or.inr ⟨huB, hvB⟩),
        absurd hadj (not_adj_of_mem_zeroDivisorPartB_of_mem_partC huB hvC)]
    · rcases mem_partA_or_partB_or_partC v with hvA | hvB | hvC
      exacts [Or.inr (Or.inl hvA),
        absurd hadj.symm (not_adj_of_mem_zeroDivisorPartB_of_mem_partC hvB huC),
        absurd hadj (isIndepSet_zeroDivisorPartC p huC hvC huv)]
  · rintro (huA | hvA | ⟨huB, hvB⟩)
    exacts [adj_of_mem_zeroDivisorPartA huA huv,
      (adj_of_mem_zeroDivisorPartA hvA huv.symm).symm, isClique_zeroDivisorPartB p huB hvB huv]

/-- Every vertex in `zeroDivisorPartA p` has closed neighborhood equal to `Set.univ`. -/
theorem closedNeighbor_eq_univ_of_mem_partA {p : ℕ} [Fact p.Prime]
    {u : Ring.nonZeroZeroDivisors (ModXPowFour p)} (hu : u ∈ zeroDivisorPartA p) :
    insert u ((SimpleGraph.zeroDivisorGraph (ModXPowFour p)).neighborSet u) = Set.univ := by
  ext v; simp only [Set.mem_insert_iff, SimpleGraph.mem_neighborSet, Set.mem_univ, iff_true]
  exact (eq_or_ne v u).imp_right fun hvu ↦ adj_of_mem_zeroDivisorPartA hu (Ne.symm hvu)

/-- Every vertex in `zeroDivisorPartB p` has closed neighborhood equal to `A ∪ B`. -/
theorem closedNeighbor_eq_of_mem_partB {p : ℕ} [Fact p.Prime]
    {u : Ring.nonZeroZeroDivisors (ModXPowFour p)} (hu : u ∈ zeroDivisorPartB p) :
    insert u ((SimpleGraph.zeroDivisorGraph (ModXPowFour p)).neighborSet u) =
      ↑(zeroDivisorPartA p ∪ zeroDivisorPartB p) := by
  have huNotA := Finset.disjoint_right.mp (disjoint_zeroDivisorPartA_partB p) hu
  ext v; simp only [Set.mem_insert_iff, SimpleGraph.mem_neighborSet, Finset.coe_union,
    Set.mem_union, Finset.mem_coe]
  by_cases huv : v = u
  · subst huv; simp [hu]
  · rw [or_iff_right huv, zeroDivisorGraph_modXPowFour_adj_iff (Ne.symm huv)]; simp [hu, huNotA]

/-- The open `neighborFinset` of a vertex in `zeroDivisorPartA p` is `Finset.univ.erase u`. -/
theorem neighborFinset_eq_univ_erase_of_mem_partA {p : ℕ} [Fact p.Prime]
    {u : Ring.nonZeroZeroDivisors (ModXPowFour p)} (hu : u ∈ zeroDivisorPartA p) :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).neighborFinset u = Finset.univ.erase u := by
  ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun hadj ↦ hadj.ne', fun hvu ↦ adj_of_mem_zeroDivisorPartA hu (Ne.symm hvu)⟩

/-- The open `neighborFinset` of a vertex in `zeroDivisorPartB p` is `(A ∪ B).erase v`. -/
theorem neighborFinset_eq_union_erase_of_mem_partB {p : ℕ} [Fact p.Prime]
    {v : Ring.nonZeroZeroDivisors (ModXPowFour p)} (hv : v ∈ zeroDivisorPartB p) :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).neighborFinset v =
      (zeroDivisorPartA p ∪ zeroDivisorPartB p).erase v := by
  have hvNotA := Finset.disjoint_right.mp (disjoint_zeroDivisorPartA_partB p) hv
  ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_union]
  by_cases hvw : w = v
  · subst hvw; simp
  · rw [and_iff_right hvw, zeroDivisorGraph_modXPowFour_adj_iff (Ne.symm hvw)]; simp [hv, hvNotA]

/-- Every vertex in `zeroDivisorPartC p` has open `neighborFinset` equal to `zeroDivisorPartA p`. -/
theorem neighborFinset_eq_partA_of_mem_partC {p : ℕ} [Fact p.Prime]
    {w : Ring.nonZeroZeroDivisors (ModXPowFour p)} (hw : w ∈ zeroDivisorPartC p) :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).neighborFinset w = zeroDivisorPartA p := by
  have hwNotA := Finset.disjoint_right.mp (disjoint_zeroDivisorPartA_partC p) hw
  have hwNotB := Finset.disjoint_right.mp (disjoint_zeroDivisorPartB_partC p) hw
  ext u; simp only [SimpleGraph.mem_neighborFinset]
  refine ⟨fun hadj ↦ ?_, fun huA ↦ (adj_of_mem_zeroDivisorPartA_of_mem_partC huA hw).symm⟩
  rcases (zeroDivisorGraph_modXPowFour_adj_iff hadj.ne).mp hadj with hwA | huA | ⟨hwB, _⟩
  exacts [absurd hwA hwNotA, huA, absurd hwB hwNotB]

/-- Every vertex in `zeroDivisorPartA p` has degree `p ^ 3 - 2`. -/
theorem degree_of_mem_zeroDivisorPartA {p : ℕ} [Fact p.Prime]
    {u : Ring.nonZeroZeroDivisors (ModXPowFour p)} (hu : u ∈ zeroDivisorPartA p) :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).degree u = p ^ 3 - 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_eq_univ_erase_of_mem_partA hu,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
    card_nonZeroZeroDivisors_modXPowFour]; omega

/-- Every vertex in `zeroDivisorPartB p` has degree `p ^ 2 - 2`. -/
theorem degree_of_mem_zeroDivisorPartB {p : ℕ} [Fact p.Prime]
    {v : Ring.nonZeroZeroDivisors (ModXPowFour p)} (hv : v ∈ zeroDivisorPartB p) :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).degree v = p ^ 2 - 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_eq_union_erase_of_mem_partB hv,
    Finset.card_erase_of_mem (Finset.mem_union_right _ hv),
    Finset.card_union_of_disjoint (disjoint_zeroDivisorPartA_partB p),
    card_zeroDivisorPartA, card_zeroDivisorPartB]
  obtain ⟨q, -, h1, h2, -, -, h5, -⟩ := exists_add_two_of_prime p; rw [h1, h2, h5]; omega

/-- Every vertex in `zeroDivisorPartC p` has degree `p - 1`. -/
theorem degree_of_mem_zeroDivisorPartC {p : ℕ} [Fact p.Prime]
    {w : Ring.nonZeroZeroDivisors (ModXPowFour p)} (hw : w ∈ zeroDivisorPartC p) :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).degree w = p - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_eq_partA_of_mem_partC hw,
    card_zeroDivisorPartA]

private lemma nonempty_zeroDivisorPartA (p : ℕ) [Fact p.Prime] :
    (zeroDivisorPartA p).Nonempty := by
  rw [← Finset.card_pos, card_zeroDivisorPartA]; have := (Fact.out : p.Prime).two_le; omega

private lemma nonempty_zeroDivisorPartC (p : ℕ) [Fact p.Prime] :
    (zeroDivisorPartC p).Nonempty := by
  rw [← Finset.card_pos, card_zeroDivisorPartC]
  obtain ⟨q, -, -, -, h3, -⟩ := exists_add_two_of_prime p; rw [h3]; omega

private lemma degree_bounds_modXPowFour {p : ℕ} [Fact p.Prime]
    (x : Ring.nonZeroZeroDivisors (ModXPowFour p)) :
    p - 1 ≤ (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).degree x ∧
      (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).degree x ≤ p ^ 3 - 2 := by
  obtain ⟨q, -, h1, -, -, -, h5, h6, -⟩ := exists_add_two_of_prime p
  rcases mem_partA_or_partB_or_partC x with hxA | hxB | hxC
  · rw [degree_of_mem_zeroDivisorPartA hxA, h1, h6]; exact ⟨by nlinarith, le_rfl⟩
  · rw [degree_of_mem_zeroDivisorPartB hxB, h1, h5, h6]; exact ⟨by nlinarith, by nlinarith⟩
  · rw [degree_of_mem_zeroDivisorPartC hxC, h1, h6]; exact ⟨le_rfl, by nlinarith⟩

/-- The maximum degree of `SimpleGraph.zeroDivisorGraph (ModXPowFour p)` is `p ^ 3 - 2`. -/
theorem maxDegree_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).maxDegree = p ^ 3 - 2 := by
  let G := SimpleGraph.zeroDivisorGraph (ModXPowFour p); refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex; exact hv ▸ (degree_bounds_modXPowFour v).2
  · obtain ⟨u, hu⟩ := nonempty_zeroDivisorPartA p
    exact degree_of_mem_zeroDivisorPartA hu ▸ G.degree_le_maxDegree u

/-- The minimum degree of `SimpleGraph.zeroDivisorGraph (ModXPowFour p)` is `p - 1`. -/
theorem minDegree_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).minDegree = p - 1 := by
  let G := SimpleGraph.zeroDivisorGraph (ModXPowFour p); refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := nonempty_zeroDivisorPartC p
    exact degree_of_mem_zeroDivisorPartC hw ▸ G.minDegree_le_degree w
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex; exact hv ▸ (degree_bounds_modXPowFour v).1

/-- For every prime `p`, `SimpleGraph.zeroDivisorGraph (ModXPowFour p)` is not regular. -/
theorem not_isRegular_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    ¬ (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).IsRegular := by
  rw [SimpleGraph.isRegular_iff_minDegree_eq_maxDegree, minDegree_zeroDivisorGraph_modXPowFour,
    maxDegree_zeroDivisorGraph_modXPowFour]
  obtain ⟨q, -, h1, -, -, -, -, h6, -⟩ := exists_add_two_of_prime p; rw [h1, h6]; intro h; nlinarith

/-- For every prime `p`, `SimpleGraph.zeroDivisorGraph (ModXPowFour p)` is connected. -/
theorem connected_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  obtain ⟨u, hu⟩ := nonempty_zeroDivisorPartA p
  exact ⟨u, fun v ↦ (eq_or_ne u v).elim (fun h ↦ h ▸ .rfl)
    fun huv ↦ (adj_of_mem_zeroDivisorPartA hu huv).reachable⟩

/-- Twice the number of edges of `SimpleGraph.zeroDivisorGraph (ModXPowFour p)` equals
`(p - 1) * (3 * p ^ 3 - p ^ 2 - 2 * p - 2)`. -/
theorem two_mul_card_edgeFinset_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    2 * (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).edgeFinset.card =
      (p - 1) * (3 * p ^ 3 - p ^ 2 - 2 * p - 2) := by
  let G := SimpleGraph.zeroDivisorGraph (ModXPowFour p)
  rw [← G.sum_degrees_eq_twice_card_edges, ← zeroDivisorPartA_union_partB_union_partC p]
  have hdisjAB_C : Disjoint (zeroDivisorPartA p ∪ zeroDivisorPartB p) (zeroDivisorPartC p) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_zeroDivisorPartA_partC p, disjoint_zeroDivisorPartB_partC p⟩
  rw [Finset.sum_union hdisjAB_C, Finset.sum_union (disjoint_zeroDivisorPartA_partB p),
    Finset.sum_congr rfl fun _ hu ↦ degree_of_mem_zeroDivisorPartA hu,
    Finset.sum_congr rfl fun _ hv ↦ degree_of_mem_zeroDivisorPartB hv,
    Finset.sum_congr rfl fun _ hw ↦ degree_of_mem_zeroDivisorPartC hw]
  simp only [Finset.sum_const, smul_eq_mul, card_zeroDivisorPartA, card_zeroDivisorPartB,
    card_zeroDivisorPartC]
  obtain ⟨q, -, h1, h2, h3, -, h5, h6, h7⟩ := exists_add_two_of_prime p
  rw [h1, h2, h3, h5, h6, h7]; ring

/-- Edge count of `SimpleGraph.zeroDivisorGraph (ModXPowFour p)` across `A`, `B`, `A–B`, `A–C`. -/
theorem card_edgeFinset_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).edgeFinset.card =
      (p - 1).choose 2 + (p - 1) * (p ^ 2 - p) + (p ^ 2 - p).choose 2 +
        (p ^ 3 - p ^ 2) * (p - 1) := by
  have hchoose : ∀ n : ℕ, 2 * n.choose 2 = n * (n - 1) := fun n ↦ by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))]
  apply Nat.mul_left_cancel zero_lt_two
  rw [two_mul_card_edgeFinset_zeroDivisorGraph_modXPowFour]
  calc (p - 1) * (3 * p ^ 3 - p ^ 2 - 2 * p - 2)
      = (p - 1) * (p - 1 - 1) + 2 * ((p - 1) * (p ^ 2 - p)) +
          (p ^ 2 - p) * (p ^ 2 - p - 1) + 2 * ((p ^ 3 - p ^ 2) * (p - 1)) := by
          obtain ⟨q, -, h1, h2, h3, -, -, -, h7⟩ := exists_add_two_of_prime p
          have hb : q + 1 - 1 = q := by omega
          have hc : q ^ 2 + 3 * q + 2 - 1 = q ^ 2 + 3 * q + 1 := by omega
          rw [h1, h2, h3, h7, hb, hc]; ring
    _ = 2 * ((p - 1).choose 2 + (p - 1) * (p ^ 2 - p) + (p ^ 2 - p).choose 2 +
          (p ^ 3 - p ^ 2) * (p - 1)) := by rw [← hchoose (p - 1), ← hchoose (p ^ 2 - p)]; ring

/-- For every prime `p`, `SimpleGraph.zeroDivisorGraph (ModXPowFour p)` has at least `7` edges. -/
theorem seven_le_card_edgeFinset_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    7 ≤ (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).edgeFinset.card := by
  have h2 := two_mul_card_edgeFinset_zeroDivisorGraph_modXPowFour p
  obtain ⟨q, -, h1, -, -, -, -, -, h7⟩ := exists_add_two_of_prime p; rw [h1, h7] at h2; nlinarith

/-- `zeroDivisorPartA p ∪ zeroDivisorPartB p` is a `(p ^ 2 - 1)`-clique in `Γ(ModXPowFour p)`. -/
theorem isNClique_zeroDivisorPartA_union_partB (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).IsNClique (p ^ 2 - 1)
      (zeroDivisorPartA p ∪ zeroDivisorPartB p) := by
  rw [SimpleGraph.isNClique_iff]; refine ⟨fun u hu v hv huv ↦ ?_, ?_⟩
  · simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hu hv
    rw [zeroDivisorGraph_modXPowFour_adj_iff huv]
    exact hu.elim Or.inl fun huB ↦ hv.elim (Or.inr ∘ Or.inl) fun hvB ↦ Or.inr (Or.inr ⟨huB, hvB⟩)
  · rw [Finset.card_union_of_disjoint (disjoint_zeroDivisorPartA_partB p),
      card_zeroDivisorPartA, card_zeroDivisorPartB]
    obtain ⟨q, -, h1, h2, -, h4, -⟩ := exists_add_two_of_prime p; rw [h1, h2, h4]; omega

/-- The clique number of `SimpleGraph.zeroDivisorGraph (ModXPowFour p)` is `p ^ 2 - 1`. -/
theorem cliqueNum_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).cliqueNum = p ^ 2 - 1 := by
  let G := SimpleGraph.zeroDivisorGraph (ModXPowFour p)
  have hAB := isNClique_zeroDivisorPartA_union_partB p
  refine le_antisymm ?_ (hAB.card_eq ▸ hAB.isClique.card_le_cliqueNum)
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum; rw [← hs.card_eq]
  by_cases hC : ∃ w ∈ s, w ∈ zeroDivisorPartC p
  · obtain ⟨w, hws, hwC⟩ := hC
    have hsub : s ⊆ insert w (zeroDivisorPartA p) := fun u hus ↦ Finset.mem_insert.mpr <|
      (eq_or_ne u w).imp_right fun huw ↦ by
        rw [← neighborFinset_eq_partA_of_mem_partC hwC, SimpleGraph.mem_neighborFinset]
        exact hs.isClique hws hus (Ne.symm huw)
    have hwNotA := Finset.disjoint_right.mp (disjoint_zeroDivisorPartA_partC p) hwC
    have hle : #s ≤ #(zeroDivisorPartA p) + 1 :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_insert_of_notMem hwNotA)
    obtain ⟨q, -, h1, -, -, h4, -⟩ := exists_add_two_of_prime p
    rw [card_zeroDivisorPartA, h1] at hle; rw [h4]; nlinarith
  · push Not at hC
    have hsub : s ⊆ zeroDivisorPartA p ∪ zeroDivisorPartB p := fun u hus ↦
      (mem_partA_or_partB_or_partC u).elim (Finset.mem_union_left _) fun hBC ↦
        hBC.elim (Finset.mem_union_right _) fun huC ↦ absurd huC (hC u hus)
    exact (Finset.card_le_card hsub).trans_eq hAB.card_eq

/-! ### 4. Block-Equitable Adjacency Matrix Factorization and `p = 3` Example -/

/-- Block sizes `![p - 1, p ^ 2 - p, p ^ 3 - p ^ 2]` of `(A, B, C)` in `Z*(ModXPowFour p)`. -/
def modXPowFourBlockSizes (p : ℕ) : Fin 3 → ℕ := ![p - 1, p ^ 2 - p, p ^ 3 - p ^ 2]
theorem modXPowFourBlockSizes_def (p : ℕ) :
    modXPowFourBlockSizes p = ![p - 1, p ^ 2 - p, p ^ 3 - p ^ 2] := rfl
@[simp, grind =] theorem modXPowFourBlockSizes_zero (p : ℕ) :
    modXPowFourBlockSizes p 0 = p - 1 := rfl
@[simp, grind =] theorem modXPowFourBlockSizes_one (p : ℕ) :
    modXPowFourBlockSizes p 1 = p ^ 2 - p := rfl
@[simp, grind =] theorem modXPowFourBlockSizes_two (p : ℕ) :
    modXPowFourBlockSizes p 2 = p ^ 3 - p ^ 2 := rfl

/-- For every prime `p`, all three blocks of `modXPowFourBlockSizes p` are nonempty. -/
theorem one_le_modXPowFourBlockSizes (p : ℕ) [Fact p.Prime] (i : Fin 3) :
    1 ≤ modXPowFourBlockSizes p i := by
  obtain ⟨q, -, h1, h2, h3, -⟩ := exists_add_two_of_prime p
  fin_cases i <;> simp [h1, h2, h3]

/-- Intra-block adjacency weights `![1, 1, 0]` for the `(A, B, C)` partition. -/
def modXPowFourIntraWeight : Fin 3 → ℝ := ![1, 1, 0]
theorem modXPowFourIntraWeight_def : modXPowFourIntraWeight = ![1, 1, 0] := rfl
@[simp, grind =] theorem modXPowFourIntraWeight_zero : modXPowFourIntraWeight 0 = 1 := rfl
@[simp, grind =] theorem modXPowFourIntraWeight_one : modXPowFourIntraWeight 1 = 1 := rfl
@[simp, grind =] theorem modXPowFourIntraWeight_two : modXPowFourIntraWeight 2 = 0 := rfl

/-- Symmetric inter-block adjacency weight matrix on `Fin 3` placing weight `1` between block `0`
(`A`) and blocks `1, 2` (`B, C`), and `0` elsewhere. -/
def modXPowFourInterWeight : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0
theorem modXPowFourInterWeight_def :
    modXPowFourInterWeight =
      Matrix.of fun i j ↦ if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0 := rfl
@[simp, grind =] theorem modXPowFourInterWeight_apply (i j : Fin 3) :
    modXPowFourInterWeight i j = if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0 := rfl

/-- The inter-block weight matrix `modXPowFourInterWeight` is symmetric. -/
theorem isSymm_modXPowFourInterWeight : modXPowFourInterWeight.IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, modXPowFourInterWeight_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit equivalence between `Ring.nonZeroZeroDivisors (ModXPowFour p)` and
`Σ i : Fin 3, Fin (modXPowFourBlockSizes p i)` mapping `A, B, C` to blocks `0, 1, 2`. -/
noncomputable def modXPowFourVertexBlockEquiv (p : ℕ) [Fact p.Prime] :
    Ring.nonZeroZeroDivisors (ModXPowFour p) ≃ Σ i : Fin 3, Fin (modXPowFourBlockSizes p i) :=
  let eA : zeroDivisorPartA p ≃ Fin (modXPowFourBlockSizes p 0) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_zeroDivisorPartA]; rfl)
  let eB : zeroDivisorPartB p ≃ Fin (modXPowFourBlockSizes p 1) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_zeroDivisorPartB]; rfl)
  let eC : zeroDivisorPartC p ≃ Fin (modXPowFourBlockSizes p 2) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_zeroDivisorPartC]; rfl)
  { toFun := fun u ↦
      if huA : u ∈ zeroDivisorPartA p then ⟨0, eA ⟨u, huA⟩⟩
      else if huB : u ∈ zeroDivisorPartB p then ⟨1, eB ⟨u, huB⟩⟩
      else ⟨2, eC ⟨u, mem_zeroDivisorPartC_of_notMem_partA_of_notMem_partB huA huB⟩⟩
    invFun := fun
      | ⟨⟨0, _⟩, k⟩ => (eA.symm k).1
      | ⟨⟨1, _⟩, k⟩ => (eB.symm k).1
      | ⟨⟨2, _⟩, k⟩ => (eC.symm k).1
    left_inv := fun u ↦ by
      dsimp only; split_ifs with huA huB
      exacts [congrArg Subtype.val (eA.symm_apply_apply ⟨u, huA⟩),
        congrArg Subtype.val (eB.symm_apply_apply ⟨u, huB⟩),
        congrArg Subtype.val (eC.symm_apply_apply _)]
    right_inv := fun ⟨i, k⟩ ↦ by
      fin_cases i
      · dsimp only; have hkA : (eA.symm k).1 ∈ zeroDivisorPartA p := (eA.symm k).2
        split_ifs; rw [Subtype.coe_eta, eA.apply_symm_apply]; rfl
      · dsimp only; have hkB : (eB.symm k).1 ∈ zeroDivisorPartB p := (eB.symm k).2
        have hkNotA := Finset.disjoint_right.mp (disjoint_zeroDivisorPartA_partB p) hkB
        split_ifs; rw [Subtype.coe_eta, eB.apply_symm_apply]; rfl
      · dsimp only; have hkC : (eC.symm k).1 ∈ zeroDivisorPartC p := (eC.symm k).2
        have hkNotA := Finset.disjoint_right.mp (disjoint_zeroDivisorPartA_partC p) hkC
        have hkNotB := Finset.disjoint_right.mp (disjoint_zeroDivisorPartB_partC p) hkC
        split_ifs; rw [Subtype.coe_eta, eC.apply_symm_apply]; rfl }

@[simp, grind =] theorem modXPowFourVertexBlockEquiv_fst_eq_zero_iff {p : ℕ} [Fact p.Prime]
    {u : Ring.nonZeroZeroDivisors (ModXPowFour p)} :
    (modXPowFourVertexBlockEquiv p u).1 = 0 ↔ u ∈ zeroDivisorPartA p := by
  dsimp only [modXPowFourVertexBlockEquiv, Equiv.coe_fn_mk]; split_ifs with huA huB <;> simp [huA]

@[simp, grind =] theorem modXPowFourVertexBlockEquiv_fst_eq_one_iff {p : ℕ} [Fact p.Prime]
    {u : Ring.nonZeroZeroDivisors (ModXPowFour p)} :
    (modXPowFourVertexBlockEquiv p u).1 = 1 ↔ u ∈ zeroDivisorPartB p := by
  dsimp only [modXPowFourVertexBlockEquiv, Equiv.coe_fn_mk]; split_ifs with huA huB
  exacts [by simp [Finset.disjoint_left.mp (disjoint_zeroDivisorPartA_partB p) huA],
    by simp [huB], by simp [huB]]

@[simp, grind =] theorem modXPowFourVertexBlockEquiv_fst_eq_two_iff {p : ℕ} [Fact p.Prime]
    {u : Ring.nonZeroZeroDivisors (ModXPowFour p)} :
    (modXPowFourVertexBlockEquiv p u).1 = 2 ↔ u ∈ zeroDivisorPartC p := by
  dsimp only [modXPowFourVertexBlockEquiv, Equiv.coe_fn_mk]
  split_ifs with huA huB
  · have h02 : (0 : Fin 3) ≠ 2 := by decide
    simp [Finset.disjoint_left.mp (disjoint_zeroDivisorPartA_partC p) huA, h02]
  · have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp [Finset.disjoint_left.mp (disjoint_zeroDivisorPartB_partC p) huB, h12]
  · simp [mem_zeroDivisorPartC_of_notMem_partA_of_notMem_partB huA huB]

/-- Under `modXPowFourVertexBlockEquiv p`, the real adjacency matrix of
`SimpleGraph.zeroDivisorGraph (ModXPowFour p)` reindexes to `Matrix.blockEquitableMatrix` with
block sizes `modXPowFourBlockSizes p`, intra-weights `![1, 1, 0]`, and `modXPowFourInterWeight`. -/
theorem reindex_adjMatrix_zeroDivisorGraph_modXPowFour (p : ℕ) [Fact p.Prime] :
    Matrix.reindex (modXPowFourVertexBlockEquiv p) (modXPowFourVertexBlockEquiv p)
        ((SimpleGraph.zeroDivisorGraph (ModXPowFour p)).adjMatrix ℝ) =
      Matrix.blockEquitableMatrix (modXPowFourBlockSizes p)
        modXPowFourIntraWeight modXPowFourInterWeight := by
  ext u v; rw [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
    Matrix.blockEquitableMatrix_apply]
  by_cases huv : u = v
  · subst huv; simp
  · have hsymm := (modXPowFourVertexBlockEquiv p).symm.injective.ne huv
    have hadj : (SimpleGraph.zeroDivisorGraph (ModXPowFour p)).Adj
        ((modXPowFourVertexBlockEquiv p).symm u) ((modXPowFourVertexBlockEquiv p).symm v) ↔
        u.1 = 0 ∨ v.1 = 0 ∨ (u.1 = 1 ∧ v.1 = 1) := by
      rw [zeroDivisorGraph_modXPowFour_adj_iff hsymm,
        ← modXPowFourVertexBlockEquiv_fst_eq_zero_iff,
        ← modXPowFourVertexBlockEquiv_fst_eq_zero_iff,
        ← modXPowFourVertexBlockEquiv_fst_eq_one_iff,
        ← modXPowFourVertexBlockEquiv_fst_eq_one_iff]; simp
    simp only [huv, ↓reduceIte, hadj]
    rcases u with ⟨i, _⟩; rcases v with ⟨j, _⟩; fin_cases i <;> fin_cases j <;> simp

/-- Concrete verification of the `p = 3` benchmark on `Γ((ℤ/3ℤ)[X]/⟨X⁴⟩)`: partition sizes
`(#A, #B, #C) = (2, 6, 18)`, order `26`, vertex degrees `(25, 7, 2)` on `(A, B, C)`, clique number
`8`, and edge count `64`. -/
theorem zeroDivisorGraph_modXPowFour_three_summary :
    #(zeroDivisorPartA 3) = 2 ∧ #(zeroDivisorPartB 3) = 6 ∧ #(zeroDivisorPartC 3) = 18 ∧
      Fintype.card (Ring.nonZeroZeroDivisors (ModXPowFour 3)) = 26 ∧
      (∀ u ∈ zeroDivisorPartA 3,
        (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).degree u = 25) ∧
      (∀ v ∈ zeroDivisorPartB 3,
        (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).degree v = 7) ∧
      (∀ w ∈ zeroDivisorPartC 3,
        (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).degree w = 2) ∧
      (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).cliqueNum = 8 ∧
      (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).edgeFinset.card = 64 := by
  refine ⟨by rw [card_zeroDivisorPartA], by rw [card_zeroDivisorPartB]; decide,
    by rw [card_zeroDivisorPartC]; decide, by rw [card_nonZeroZeroDivisors_modXPowFour]; decide,
    fun _ hu ↦ by rw [degree_of_mem_zeroDivisorPartA hu]; decide,
    fun _ hv ↦ by rw [degree_of_mem_zeroDivisorPartB hv]; decide,
    fun _ hw ↦ by rw [degree_of_mem_zeroDivisorPartC hw],
    by rw [cliqueNum_zeroDivisorGraph_modXPowFour]; decide,
    by rw [card_edgeFinset_zeroDivisorGraph_modXPowFour]; decide⟩

/-- Counterexample at `p = 3` showing that the literal displayed set-builder constraints for `B`
(`l x^3 + l x^2` with repeated coefficient `l`) and `C` (`m x^3 + l x^2 + k x` with `m ≠ 0`) fail:
the first subset has cardinality `2 ≠ 6`, and the second subset is not an independent set in
`SimpleGraph.zeroDivisorGraph (ModXPowFour 3)`. -/
theorem counterexample_displayed_partB_partC_three :
    let V := Ring.nonZeroZeroDivisors (ModXPowFour 3)
    let B' : Finset V := Finset.univ.filter fun u ↦
      modXPowFourEquiv 3 u.1 1 = 0 ∧ modXPowFourEquiv 3 u.1 2 ≠ 0 ∧
        modXPowFourEquiv 3 u.1 3 = modXPowFourEquiv 3 u.1 2
    let C' : Finset V := Finset.univ.filter fun w ↦ modXPowFourEquiv 3 w.1 3 ≠ 0
    B'.card = 2 ∧ B'.card ≠ 3 * (3 - 1) ∧
      ¬ (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).IsIndepSet (C' : Set V) := by
  intro V B' C'
  have hB'_card : B'.card = 2 := by
    let f : {x : ZMod 3 // x ≠ 0} → V := fun x ↦ ⟨(modXPowFourEquiv 3).symm ![0, 0, x.1, x.1],
      mem_nonZeroZeroDivisors_modXPowFour_iff.mpr <| by
        rw [(modXPowFourEquiv 3).apply_symm_apply]; exact ⟨rfl, Or.inr (Or.inl x.2)⟩⟩
    have hf_inj : Function.Injective f := fun x y hxy ↦ Subtype.ext <| by
      have h := congrArg (fun u : V ↦ modXPowFourEquiv 3 u.1 2) hxy
      dsimp only [f] at h; rw [(modXPowFourEquiv 3).apply_symm_apply,
        (modXPowFourEquiv 3).apply_symm_apply] at h; exact h
    have hf_range : B' = Finset.image f Finset.univ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, B']
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, ?_⟩
      · refine ⟨⟨modXPowFourEquiv 3 u.1 2, h2⟩, Subtype.ext <| (modXPowFourEquiv 3).injective ?_⟩
        dsimp only [f]; rw [(modXPowFourEquiv 3).apply_symm_apply]; ext i; fin_cases i
        exacts [((mem_nonZeroZeroDivisors_modXPowFour_iff.mp u.2).1).symm, h1.symm, rfl, h3.symm]
      · rintro ⟨x, rfl⟩; dsimp only [f]; rw [(modXPowFourEquiv 3).apply_symm_apply]
        exact ⟨rfl, x.2, rfl⟩
    rw [hf_range, Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
      card_subtype_ne_zero, ZMod.card]
  have hnot : ¬ (SimpleGraph.zeroDivisorGraph (ModXPowFour 3)).IsIndepSet (C' : Set V) := by
    let u₁ : V := ⟨(modXPowFourEquiv 3).symm ![0, 0, 0, 1],
      mem_nonZeroZeroDivisors_modXPowFour_iff.mpr <| by
        rw [(modXPowFourEquiv 3).apply_symm_apply]; exact ⟨rfl, Or.inr (Or.inr (by decide))⟩⟩
    let u₂ : V := ⟨(modXPowFourEquiv 3).symm ![0, 0, 0, 2],
      mem_nonZeroZeroDivisors_modXPowFour_iff.mpr <| by
        rw [(modXPowFourEquiv 3).apply_symm_apply]; exact ⟨rfl, Or.inr (Or.inr (by decide))⟩⟩
    have hu₁A : u₁ ∈ zeroDivisorPartA 3 := mem_zeroDivisorPartA_iff.mpr <| by
      dsimp only [u₁]; rw [(modXPowFourEquiv 3).apply_symm_apply]; exact ⟨rfl, rfl, rfl, by decide⟩
    have hu₂A : u₂ ∈ zeroDivisorPartA 3 := mem_zeroDivisorPartA_iff.mpr <| by
      dsimp only [u₂]; rw [(modXPowFourEquiv 3).apply_symm_apply]; exact ⟨rfl, rfl, rfl, by decide⟩
    have hu₁C : u₁ ∈ (C' : Set V) := Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by dsimp only [u₁]; rw [(modXPowFourEquiv 3).apply_symm_apply]; decide⟩)
    have hu₂C : u₂ ∈ (C' : Set V) := Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by dsimp only [u₂]; rw [(modXPowFourEquiv 3).apply_symm_apply]; decide⟩)
    have hne : u₁ ≠ u₂ := fun h ↦ by
      have h3 := congrArg (fun u : V ↦ modXPowFourEquiv 3 u.1 3) h; dsimp only [u₁, u₂] at h3
      rw [(modXPowFourEquiv 3).apply_symm_apply, (modXPowFourEquiv 3).apply_symm_apply] at h3
      exact absurd h3 (by decide)
    intro hindep; exact hindep hu₁C hu₂C hne (isClique_zeroDivisorPartA (p := 3) hu₁A hu₂A hne)
  exact ⟨hB'_card, by omega, hnot⟩

end Papers.arxiv_2401_02554
