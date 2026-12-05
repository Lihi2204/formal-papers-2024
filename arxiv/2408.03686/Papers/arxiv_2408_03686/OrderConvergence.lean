module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, "On collectively
   sigma-Levi sets of operators", arXiv:2408.03686 (v1, 2024-08-07),
   https://arxiv.org/abs/2408.03686v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Set.Countable

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TFAE

/-!
# Collective Order Convergence and Sequential Collective Order Completeness

This module formalizes Section 2 of Emelyanov's paper *On collectively $\sigma$-Levi sets of
operators* (`arXiv:2408.03686`, `main.tex`, lines 260–330 and
383–432), together with the local infrastructure for sequential order convergence
(`VectorLattice.SeqOrderConverges`), sequential order-Cauchy sequences
(`VectorLattice.IsSeqOrderCauchy`), sequential order completeness
(`VectorLattice.IsSeqOrderComplete`), and Dedekind $\sigma$-completeness
(`Order.IsDedekindSigmaComplete`):

1. **Collective order convergence (`\label{COCS}`, lines 269–281)**:
   - `Papers.arxiv_2408_03686.CollOrderConverges`,
     `Papers.arxiv_2408_03686.CollOrderConvergent`,
     `Papers.arxiv_2408_03686.CollOrderNull`, and `Papers.arxiv_2408_03686.seqSolidHull`.
2. **Elementary properties of collective order convergence (`\label{elem prop}`, lines 287–315)**:
   - Closure under binary unions (`i)`), linear combinations
     $\alpha \mathcal{A} + \beta \mathcal{B}$ (`ii)`), pointwise modulus $|\mathcal{A}|$ (`iii)`),
     and convex hulls $\mathrm{co}(\mathcal{A})$ (`iv)`).
   - Uniqueness of collective order limits (`v)`), translation to collective order-null sets
     (`vi)`), and singleton equivalence with `VectorLattice.SeqOrderConverges` (`vii)`).
3. **Counterexample remarks following Proposition 1 (lines 317–329)**:
   - Non-preservation of collective order convergence under solid hulls on any nontrivial real
     vector lattice (`not_collOrderConvergent_seqSolidHull_const`).
   - Failure of collective order-nullness for the scalar-multiples family
     $\{(\lambda a_n)_n : \lambda \in \mathbb{R}\}$ of a nonzero order-null sequence in an
     Archimedean real vector lattice (`not_collOrderNull_smul_orbit`), together with sharpness on
     the non-Archimedean lexicographic plane `ℝ ×ₗ ℝ` (`collOrderNull_smul_orbit_realLexProd`).
   - Failure of collective order-nullness for the Kronecker-delta family
     $\{(\delta_k^n)_n : k \in \mathbb{N}\}$ in $\mathbb{R}^{\mathbb{N}}$
     (`seqOrderConverges_kroneckerSeq`, `not_collOrderNull_range_kroneckerSeq`).
4. **Collective order-Cauchy sets and sequential collective order completeness
   (`\label{COCompleteS}` and `\label{elem complete}`, lines 386–431)**:
   - `Papers.arxiv_2408_03686.IsCollOrderCauchy` and
     `Papers.arxiv_2408_03686.IsSeqCollOrderComplete`.
   - Four-way `List.TFAE` equivalence `Papers.arxiv_2408_03686.isSeqOrderComplete_tfae` and
     pairwise
     equivalences between `IsSeqCollOrderComplete` and `IsSeqOrderComplete`, plus the Dedekind
     $\sigma$-completeness bridge and concrete witnesses on $\mathbb{R}$, $\mathbb{Q}$, and
     $\mathbb{R}^{\mathbb{N}}$.

## Main declarations

- `Papers.arxiv_2408_03686.tendstoDown_add_zero_nat`,
  `Papers.arxiv_2408_03686.CollOrderConverges`, `Papers.arxiv_2408_03686.CollOrderConvergent`,
  `Papers.arxiv_2408_03686.CollOrderNull`, `Papers.arxiv_2408_03686.seqSolidHull`
- `Papers.arxiv_2408_03686.CollOrderConvergent.union`,
  `Papers.arxiv_2408_03686.CollOrderConvergent.smul_add_smul`,
  `Papers.arxiv_2408_03686.CollOrderConvergent.abs`,
  `Papers.arxiv_2408_03686.CollOrderConvergent.convexHull`,
  `Papers.arxiv_2408_03686.CollOrderConverges.eq_on`,
  `Papers.arxiv_2408_03686.collOrderConverges_iff_collOrderNull_sub`,
  `Papers.arxiv_2408_03686.seqOrderConverges_iff_collOrderConverges_singleton`,
  `Papers.arxiv_2408_03686.exists_seqOrderConverges_iff_collOrderConvergent_singleton`
- `Papers.arxiv_2408_03686.paritySeq`,
  `Papers.arxiv_2408_03686.not_seqOrderConverges_paritySeq_smul`,
  `Papers.arxiv_2408_03686.not_collOrderConvergent_seqSolidHull_const`,
  `Papers.arxiv_2408_03686.not_collOrderNull_smul_orbit`,
  `Papers.arxiv_2408_03686.not_collOrderConvergent_smul_orbit`,
  `Papers.arxiv_2408_03686.instPosSMulMonoRealLexProd`,
  `Papers.arxiv_2408_03686.collOrderNull_smul_orbit_realLexProd`,
  `Papers.arxiv_2408_03686.kroneckerSeq`,
  `Papers.arxiv_2408_03686.seqOrderConverges_kroneckerSeq`,
  `Papers.arxiv_2408_03686.not_collOrderNull_range_kroneckerSeq`,
  `Papers.arxiv_2408_03686.not_collOrderConvergent_range_kroneckerSeq`
- `Papers.arxiv_2408_03686.IsCollOrderCauchy`, `Papers.arxiv_2408_03686.IsSeqCollOrderComplete`,
  `Papers.arxiv_2408_03686.isSeqOrderComplete_tfae`,
  `Papers.arxiv_2408_03686.isSeqCollOrderComplete_iff_isSeqOrderComplete`,
  `Papers.arxiv_2408_03686.isSeqCollOrderComplete_of_isDedekindSigmaComplete`

## Source correspondence

- `main.tex`:
  - Section 1, lines 74–81: `VectorLattice.SeqOrderConverges`, `VectorLattice.IsSeqOrderCauchy`,
    `VectorLattice.IsSeqOrderComplete`.
  - Section 2, Definition `\label{COCS}` (`lines 269--281`):
    `Papers.arxiv_2408_03686.CollOrderConverges`,
    `Papers.arxiv_2408_03686.CollOrderConvergent`, `Papers.arxiv_2408_03686.CollOrderNull`.
  - Section 2, Proposition `\label{elem prop}` (`lines 287--315`):
    `Papers.arxiv_2408_03686.CollOrderConvergent.union`,
    `Papers.arxiv_2408_03686.CollOrderConvergent.smul_add_smul`,
    `Papers.arxiv_2408_03686.CollOrderConvergent.abs`,
    `Papers.arxiv_2408_03686.CollOrderConvergent.convexHull`,
    `Papers.arxiv_2408_03686.CollOrderConverges.eq_on`,
    `Papers.arxiv_2408_03686.collOrderConverges_iff_collOrderNull_sub`,
    `Papers.arxiv_2408_03686.seqOrderConverges_iff_collOrderConverges_singleton`,
    `Papers.arxiv_2408_03686.exists_seqOrderConverges_iff_collOrderConvergent_singleton`.
  - Section 2, post-Proposition 1 remarks (`lines 317--329`):
    `Papers.arxiv_2408_03686.seqSolidHull`,
    `Papers.arxiv_2408_03686.not_collOrderConvergent_seqSolidHull_const`,
    `Papers.arxiv_2408_03686.not_collOrderNull_smul_orbit`,
    `Papers.arxiv_2408_03686.kroneckerSeq`,
    `Papers.arxiv_2408_03686.seqOrderConverges_kroneckerSeq`,
    `Papers.arxiv_2408_03686.not_collOrderNull_range_kroneckerSeq`.
  - Section 2, Definition `\label{COCompleteS}` (`lines 386--394`):
    `Papers.arxiv_2408_03686.IsCollOrderCauchy`,
    `Papers.arxiv_2408_03686.IsSeqCollOrderComplete`.
  - Section 2, Proposition `\label{elem complete}` (`lines 401--431`):
    `Papers.arxiv_2408_03686.isSeqOrderComplete_tfae`,
    `Papers.arxiv_2408_03686.isSeqCollOrderComplete_iff_isSeqOrderComplete`,
    `Papers.arxiv_2408_03686.isSeqCollOrderComplete_of_isDedekindSigmaComplete`.

## Formalization Notes

None in this module (Theorem 1 `\label{elem BL prop}` and its erratum are formalized in
`BanachLatticeSeries.lean` and `Errata.lean`).
-/

@[expose] public section

namespace Order

/-- A preorder `E` is *Dedekind $\sigma$-complete* if every nonempty countable bounded-above
subset has a least upper bound. -/
class IsDedekindSigmaComplete (E : Type*) [Preorder E] : Prop where
  /-- Every nonempty countable bounded-above subset has a least upper bound. -/
  exists_isLUB_of_countable :
    ∀ ⦃S : Set E⦄, S.Nonempty → S.Countable → BddAbove S → ∃ u : E, IsLUB S u

/-- Every conditionally complete lattice is Dedekind $\sigma$-complete. -/
instance (priority := 100) instIsDedekindSigmaCompleteOfConditionallyCompleteLattice
    (E : Type*) [ConditionallyCompleteLattice E] : IsDedekindSigmaComplete E where
  exists_isLUB_of_countable _ hne _ hbdd := ⟨sSup _, isLUB_csSup hne hbdd⟩

/-- Pointwise products of Dedekind $\sigma$-complete preorders are Dedekind $\sigma$-complete. -/
instance instIsDedekindSigmaCompletePi {ι : Type*} {E : ι → Type*}
    [∀ i, Preorder (E i)] [∀ i, IsDedekindSigmaComplete (E i)] :
    IsDedekindSigmaComplete (∀ i, E i) where
  exists_isLUB_of_countable S hne hcnt hbdd := by
    have hcoord : ∀ i : ι, ∃ u : E i,
        IsLUB ((fun f : ∀ j, E j ↦ f i) '' S) u := fun i ↦ by
      rcases hne with ⟨f, hf⟩
      rcases hbdd with ⟨g, hg⟩
      exact IsDedekindSigmaComplete.exists_isLUB_of_countable ⟨f i, f, hf, rfl⟩
        (hcnt.image _) ⟨g i, by rintro _ ⟨h, hh, rfl⟩; exact hg hh i⟩
    choose u hu using hcoord
    refine ⟨u, ?_, ?_⟩
    · intro f hf i
      exact (hu i).1 ⟨f, hf, rfl⟩
    · intro g hg i
      exact (hu i).2 (by rintro _ ⟨f, hf, rfl⟩; exact hg hf i)

end Order

namespace VectorLattice

/-- `TendstoDown p a` means `p` is antitone and `a` is the greatest lower bound of its range. -/
def TendstoDown {ι E : Type*} [Preorder ι] [Preorder E] (p : ι → E) (a : E) : Prop :=
  Antitone p ∧ IsGLB (Set.range p) a

/-- Extract antitonicity from `TendstoDown`. -/
theorem TendstoDown.antitone {ι E : Type*} [Preorder ι] [Preorder E] {p : ι → E} {a : E}
    (h : TendstoDown p a) : Antitone p := h.1

/-- Extract the greatest-lower-bound property from `TendstoDown`. -/
theorem TendstoDown.isGLB {ι E : Type*} [Preorder ι] [Preorder E] {p : ι → E} {a : E}
    (h : TendstoDown p a) : IsGLB (Set.range p) a := h.2

/-- Every term of a family decreasing to `0` is nonnegative. -/
theorem TendstoDown.nonneg {ι E : Type*} [Preorder ι] [Preorder E] [Zero E]
    {p : ι → E} (h : TendstoDown p 0) (i : ι) : 0 ≤ p i :=
  h.2.1 ⟨i, rfl⟩

/-- Product sum of two families decreasing to `0` decreases to `0`. -/
theorem TendstoDown.add_zero {ι κ E : Type*} [Preorder ι] [Preorder κ]
    [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
    {p : ι → E} {q : κ → E} (hp : TendstoDown p 0) (hq : TendstoDown q 0) :
    TendstoDown (fun r : ι × κ ↦ p r.1 + q r.2) 0 := by
  refine ⟨fun _ _ h ↦ add_le_add (hp.1 h.1) (hq.1 h.2), ?_, ?_⟩
  · rintro _ ⟨r, rfl⟩
    exact add_nonneg (hp.nonneg r.1) (hq.nonneg r.2)
  · intro w hw
    refine hq.2.2 ?_
    rintro _ ⟨j, rfl⟩
    have hsub : w - q j ≤ 0 := hp.2.2 ?_
    · exact sub_nonpos.mp hsub
    · rintro _ ⟨i, rfl⟩
      exact sub_le_iff_le_add.mpr (hw ⟨(i, j), rfl⟩)

/-- Precomposition of a downward-convergent family with a monotone cofinal map preserves the
limit. -/
theorem TendstoDown.comp_monotone_cofinal {ι κ E : Type*} [Preorder ι] [Preorder κ] [Preorder E]
    {p : κ → E} {a : E} (hp : TendstoDown p a) {φ : ι → κ} (hφ : Monotone φ)
    (hcof : ∀ k : κ, ∃ i : ι, k ≤ φ i) :
    TendstoDown (fun i ↦ p (φ i)) a := by
  refine ⟨fun _ _ h ↦ hp.1 (hφ h), ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hp.2.1 ⟨φ i, rfl⟩
  · intro w hw
    refine hp.2.2 ?_
    rintro _ ⟨k, rfl⟩
    obtain ⟨i, hi⟩ := hcof k
    exact (hw ⟨i, rfl⟩).trans (hp.1 hi)

/-- Scaling a family decreasing to `0` by a nonnegative real scalar decreases to `0`. -/
theorem TendstoDown.smul_zero_of_nonneg {ι E : Type*} [Preorder ι] [Nonempty ι]
    [AddCommGroup E] [PartialOrder E] [Module ℝ E] [PosSMulMono ℝ E]
    {p : ι → E} (hp : TendstoDown p 0) {r : ℝ} (hr : 0 ≤ r) :
    TendstoDown (fun i ↦ r • p i) 0 := by
  refine ⟨fun _ _ h ↦ smul_le_smul_of_nonneg_left (hp.1 h) hr, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact smul_nonneg hr (hp.nonneg i)
  · intro w hw
    rcases hr.eq_or_lt with rfl | hrpos
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      simpa using hw ⟨i₀, rfl⟩
    · have hinv : r⁻¹ • w ≤ 0 := hp.2.2 ?_
      · have := smul_le_smul_of_nonneg_left hinv hrpos.le
        simpa [smul_smul, mul_inv_cancel₀ hrpos.ne'] using this
      · rintro _ ⟨i, rfl⟩
        have := smul_le_smul_of_nonneg_left (hw ⟨i, rfl⟩) (inv_nonneg.mpr hrpos.le)
        simpa [smul_smul, inv_mul_cancel₀ hrpos.ne'] using this

/-- Positive homogeneity of modulus in a real vector lattice: `|r • x| = |r| • |x|`. -/
theorem abs_smul {E : Type*} [AddCommGroup E] [Lattice E]
    [Module ℝ E] [PosSMulMono ℝ E] (r : ℝ) (x : E) :
    |r • x| = |r| • |x| := by
  have hnonneg : ∀ {c : ℝ}, 0 ≤ c → ∀ y : E, |c • y| = c • |y| := fun {c} hc y ↦ by
    rcases hc.eq_or_lt with rfl | hcpos
    · simp [abs]
    · apply le_antisymm
      · exact sup_le (smul_le_smul_of_nonneg_left (le_abs_self y) hcpos.le)
          (by simpa [smul_neg] using smul_le_smul_of_nonneg_left (neg_le_abs y) hcpos.le)
      · have h1 : y ≤ c⁻¹ • |c • y| := by
          have := smul_le_smul_of_nonneg_left (le_abs_self (c • y)) (inv_nonneg.mpr hcpos.le)
          simpa [smul_smul, inv_mul_cancel₀ hcpos.ne'] using this
        have h2 : -y ≤ c⁻¹ • |c • y| := by
          have := smul_le_smul_of_nonneg_left (neg_le_abs (c • y)) (inv_nonneg.mpr hcpos.le)
          simpa [smul_neg, smul_smul, inv_mul_cancel₀ hcpos.ne'] using this
        have hle : |y| ≤ c⁻¹ • |c • y| := sup_le h1 h2
        have h3 := smul_le_smul_of_nonneg_left hle hcpos.le
        simpa [smul_smul, mul_inv_cancel₀ hcpos.ne'] using h3
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr, hnonneg hr]
  · rw [abs_of_nonpos hr]
    have hneg : r • x = -((-r) • x) := by simp
    rw [hneg, abs_neg, hnonneg (neg_nonneg.mpr hr)]

/-- An *Archimedean lattice-ordered group*: if `0 ≤ x`, `0 ≤ y`, and `n • x ≤ y` for all
`n : ℕ`, then `x = 0`. -/
class IsArchimedeanLatticeGroup (E : Type*) [AddCommGroup E] [Lattice E] : Prop where
  /-- Archimedean property on positive elements. -/
  eq_zero_of_forall_nsmul_le :
    ∀ ⦃x y : E⦄, 0 ≤ x → 0 ≤ y → (∀ n : ℕ, n • x ≤ y) → x = 0

/-- In an Archimedean real vector lattice, if `w ≤ ε • v` for all `ε > 0` with `0 ≤ v`, then
`w ≤ 0`. -/
theorem IsArchimedeanLatticeGroup.le_zero_of_forall_pos_smul {E : Type*}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
    [IsArchimedeanLatticeGroup E] {v w : E} (hv : 0 ≤ v)
    (h : ∀ ε : ℝ, 0 < ε → w ≤ ε • v) : w ≤ 0 := by
  have hnsmul : ∀ n : ℕ, n • w⁺ ≤ v := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hv
    · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hwle : w⁺ ≤ ((n : ℝ)⁻¹) • v :=
        sup_le (h _ (inv_pos.mpr hnpos)) (smul_nonneg (inv_nonneg.mpr hnpos.le) hv)
      have := smul_le_smul_of_nonneg_left hwle hnpos.le
      simpa [Nat.cast_smul_eq_nsmul, smul_smul, mul_inv_cancel₀ hnpos.ne'] using this
  have h0 : w⁺ = 0 :=
    IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (posPart_nonneg w) hv hnsmul
  exact posPart_eq_zero.mp h0

/-- Sequential order convergence `x_n →^o a`: there exists `p ↓ 0` with `|x n - a| ≤ p n` for
all `n`. -/
def SeqOrderConverges {E : Type*} [AddCommGroup E] [Lattice E] (x : ℕ → E) (a : E) : Prop :=
  ∃ p : ℕ → E, TendstoDown p 0 ∧ ∀ n : ℕ, |x n - a| ≤ p n

/-- Definitional unfolding of `SeqOrderConverges`. -/
@[simp, grind =]
theorem seqOrderConverges_iff {E : Type*} [AddCommGroup E] [Lattice E] {x : ℕ → E} {a : E} :
    SeqOrderConverges x a ↔
      ∃ p : ℕ → E, TendstoDown p 0 ∧ ∀ n : ℕ, |x n - a| ≤ p n :=
  Iff.rfl

/-- Eventual domination by `p ↓ 0` is equivalent to `SeqOrderConverges`. -/
theorem seqOrderConverges_iff_strongOrderTendsto {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {x : ℕ → E} {a : E} :
    SeqOrderConverges x a ↔
      ∃ p : ℕ → E, TendstoDown p 0 ∧ ∃ N : ℕ, ∀ n ≥ N, |x n - a| ≤ p n := by
  constructor
  · rintro ⟨p, hp, hb⟩
    exact ⟨p, hp, 0, fun n _ ↦ hb n⟩
  · rintro ⟨p, hp, N, hb⟩
    let M : E := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun k ↦ |x k - a|)
    let q : ℕ → E := fun n ↦ if n < N then p 0 ⊔ M else p n
    refine ⟨q, ⟨?_, ?_, ?_⟩, fun n ↦ ?_⟩
    · intro i j hij
      dsimp only [q]
      split_ifs with hj hi hi
      · exact le_rfl
      · omega
      · exact (hp.1 (Nat.zero_le j)).trans le_sup_left
      · exact hp.1 hij
    · rintro _ ⟨n, rfl⟩
      dsimp only [q]
      split_ifs
      · exact (hp.nonneg 0).trans le_sup_left
      · exact hp.nonneg n
    · intro w hw
      have hshift : TendstoDown (fun k ↦ p (k + N)) 0 :=
        hp.comp_monotone_cofinal (fun _ _ h ↦ Nat.add_le_add_right h N)
          (fun k ↦ ⟨k, Nat.le_add_right k N⟩)
      refine hshift.2.2 ?_
      rintro _ ⟨k, rfl⟩
      have hnotlt : ¬ (k + N < N) := by omega
      have hqeq : q (k + N) = p (k + N) := by simp [q, hnotlt]
      simpa [hqeq] using hw ⟨k + N, rfl⟩
    · dsimp only [q]
      split_ifs with hn
      · refine le_trans ?_ le_sup_right
        exact Finset.le_sup' (fun k ↦ |x k - a|) (Finset.mem_range.mpr (by omega))
      · exact hb n (Nat.not_lt.mp hn)

/-- Constant sequences sequentially order-converge to their value. -/
theorem seqOrderConverges_const {E : Type*} [AddCommGroup E] [Lattice E] (a : E) :
    SeqOrderConverges (fun _ : ℕ ↦ a) a := by
  refine ⟨fun _ ↦ 0, ⟨fun _ _ _ ↦ le_rfl, ?_, ?_⟩, fun _ ↦ by simp [abs]⟩
  · rintro _ ⟨_, rfl⟩; exact le_rfl
  · intro w hw; exact hw ⟨0, rfl⟩

/-- Sequential order limits are unique. -/
theorem SeqOrderConverges.unique {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    {x : ℕ → E} {a b : E} (ha : SeqOrderConverges x a) (hb : SeqOrderConverges x b) :
    a = b := by
  obtain ⟨p, hp, hpa⟩ := ha
  obtain ⟨q, hq, hqb⟩ := hb
  have hpq : TendstoDown (fun n ↦ p n + q n) 0 :=
    (hp.add_zero hq).comp_monotone_cofinal (φ := fun n : ℕ ↦ (n, n)) (fun _ _ h ↦ ⟨h, h⟩)
      (fun r ↦ ⟨max r.1 r.2, le_max_left r.1 r.2, le_max_right r.1 r.2⟩)
  have hle : |a - b| ≤ 0 := hpq.2.2 <| by
    rintro _ ⟨n, rfl⟩
    calc |a - b| = |(a - x n) + (x n - b)| := by abel_nf
      _ ≤ |a - x n| + |x n - b| := abs_add_le _ _
      _ = |x n - a| + |x n - b| := by rw [abs_sub_comm]
      _ ≤ p n + q n := add_le_add (hpa n) (hqb n)
  exact sub_eq_zero.mp (le_antisymm ((le_abs_self _).trans hle)
    (neg_nonpos.mp ((neg_le_abs _).trans hle)))

/-- Addition preserves sequential order convergence. -/
theorem SeqOrderConverges.add {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    {x y : ℕ → E} {a b : E} (hx : SeqOrderConverges x a) (hy : SeqOrderConverges y b) :
    SeqOrderConverges (fun n ↦ x n + y n) (a + b) := by
  obtain ⟨p, hp, hpx⟩ := hx
  obtain ⟨q, hq, hqy⟩ := hy
  refine ⟨fun n ↦ p n + q n,
    (hp.add_zero hq).comp_monotone_cofinal (φ := fun n : ℕ ↦ (n, n)) (fun _ _ h ↦ ⟨h, h⟩)
      (fun r ↦ ⟨max r.1 r.2, le_max_left r.1 r.2, le_max_right r.1 r.2⟩),
    fun n ↦ ?_⟩
  calc |x n + y n - (a + b)| = |(x n - a) + (y n - b)| := by abel_nf
    _ ≤ |x n - a| + |y n - b| := abs_add_le _ _
    _ ≤ p n + q n := add_le_add (hpx n) (hqy n)

/-- Scalar multiplication preserves sequential order convergence in a real vector lattice. -/
theorem SeqOrderConverges.smul {E : Type*} [AddCommGroup E] [Lattice E]
    [Module ℝ E] [PosSMulMono ℝ E] {x : ℕ → E} {a : E}
    (hx : SeqOrderConverges x a) (r : ℝ) :
    SeqOrderConverges (fun n ↦ r • x n) (r • a) := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨fun n ↦ |r| • p n, hp.smul_zero_of_nonneg (abs_nonneg r), fun n ↦ ?_⟩
  rw [← smul_sub, abs_smul]
  exact smul_le_smul_of_nonneg_left (hpx n) (abs_nonneg r)

/-- Negation preserves sequential order convergence. -/
theorem SeqOrderConverges.neg {E : Type*} [AddCommGroup E] [Lattice E]
    {x : ℕ → E} {a : E} (hx : SeqOrderConverges x a) :
    SeqOrderConverges (fun n ↦ -x n) (-a) := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p, hp, fun n ↦ ?_⟩
  simpa [sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm] using hpx n

/-- Finite sums preserve sequential order convergence. -/
theorem SeqOrderConverges.finset_sum {ι E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {f : ι → ℕ → E} {a : ι → E} (s : Finset ι)
    (h : ∀ i ∈ s, SeqOrderConverges (f i) (a i)) :
    SeqOrderConverges (fun n ↦ ∑ i ∈ s, f i n) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using seqOrderConverges_const (0 : E)
  | @insert i s hi ih =>
    have hi' := h i (Finset.mem_insert_self i s)
    have hs' := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using hi'.add hs'

/-- Sequential order-Cauchy condition: there exists `p ↓ 0` with `|x m₁ - x m₂| ≤ p n`
whenever `n ≤ m₁` and `n ≤ m₂`. -/
def IsSeqOrderCauchy {E : Type*} [AddCommGroup E] [Lattice E] (x : ℕ → E) : Prop :=
  ∃ p : ℕ → E, TendstoDown p 0 ∧
    ∀ n m₁ m₂ : ℕ, n ≤ m₁ → n ≤ m₂ → |x m₁ - x m₂| ≤ p n

/-- Definitional unfolding of `IsSeqOrderCauchy`. -/
@[simp, grind =]
theorem isSeqOrderCauchy_iff {E : Type*} [AddCommGroup E] [Lattice E] {x : ℕ → E} :
    IsSeqOrderCauchy x ↔
      ∃ p : ℕ → E, TendstoDown p 0 ∧
        ∀ n m₁ m₂ : ℕ, n ≤ m₁ → n ≤ m₂ → |x m₁ - x m₂| ≤ p n :=
  Iff.rfl

/-- Addition preserves the sequential order-Cauchy property. -/
theorem IsSeqOrderCauchy.add {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    {x y : ℕ → E} (hx : IsSeqOrderCauchy x) (hy : IsSeqOrderCauchy y) :
    IsSeqOrderCauchy (fun n ↦ x n + y n) := by
  obtain ⟨p, hp, hpx⟩ := hx; obtain ⟨q, hq, hqy⟩ := hy
  refine ⟨fun n ↦ p n + q n, (hp.add_zero hq).comp_monotone_cofinal (φ := fun n : ℕ ↦ (n, n))
    (fun _ _ h ↦ ⟨h, h⟩) (fun r ↦ ⟨max r.1 r.2, le_max_left _ _, le_max_right _ _⟩),
    fun n m₁ m₂ h₁ h₂ ↦ ?_⟩
  calc |x m₁ + y m₁ - (x m₂ + y m₂)| = |(x m₁ - x m₂) + (y m₁ - y m₂)| := by abel_nf
    _ ≤ |x m₁ - x m₂| + |y m₁ - y m₂| := abs_add_le _ _
    _ ≤ p n + q n := add_le_add (hpx n m₁ m₂ h₁ h₂) (hqy n m₁ m₂ h₁ h₂)

/-- Scalar multiplication preserves the sequential order-Cauchy property. -/
theorem IsSeqOrderCauchy.smul {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
    [PosSMulMono ℝ E] {x : ℕ → E} (hx : IsSeqOrderCauchy x) (r : ℝ) :
    IsSeqOrderCauchy (fun n ↦ r • x n) := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨fun n ↦ |r| • p n, hp.smul_zero_of_nonneg (abs_nonneg r), fun n m₁ m₂ h₁ h₂ ↦ ?_⟩
  rw [← smul_sub, abs_smul]
  exact smul_le_smul_of_nonneg_left (hpx n m₁ m₂ h₁ h₂) (abs_nonneg r)

/-- Negation preserves the sequential order-Cauchy property. -/
theorem IsSeqOrderCauchy.neg {E : Type*} [AddCommGroup E] [Lattice E] {x : ℕ → E}
    (hx : IsSeqOrderCauchy x) : IsSeqOrderCauchy (fun n ↦ -x n) := by
  obtain ⟨p, hp, hpx⟩ := hx
  exact ⟨p, hp, fun n m₁ m₂ h₁ h₂ ↦ by
    simpa [sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm] using hpx n m₁ m₂ h₁ h₂⟩

/-- Every sequentially order-convergent sequence is sequentially order-Cauchy. -/
theorem SeqOrderConverges.isSeqOrderCauchy {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {x : ℕ → E} {a : E} (hx : SeqOrderConverges x a) :
    IsSeqOrderCauchy x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨fun n ↦ p n + p n,
    (hp.add_zero hp).comp_monotone_cofinal (φ := fun n : ℕ ↦ (n, n)) (fun _ _ h ↦ ⟨h, h⟩)
      (fun r ↦ ⟨max r.1 r.2, le_max_left r.1 r.2, le_max_right r.1 r.2⟩),
    fun n m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  calc |x m₁ - x m₂| = |(x m₁ - a) + (a - x m₂)| := by abel_nf
    _ ≤ |x m₁ - a| + |a - x m₂| := abs_add_le _ _
    _ = |x m₁ - a| + |x m₂ - a| := by rw [abs_sub_comm a (x m₂)]
    _ ≤ p m₁ + p m₂ := add_le_add (hpx m₁) (hpx m₂)
    _ ≤ p n + p n := add_le_add (hp.1 hm₁) (hp.1 hm₂)

/-- A lattice-ordered abelian group `E` is *sequentially order complete* if every sequentially
order-Cauchy sequence in `E` sequentially order-converges. -/
class IsSeqOrderComplete (E : Type*) [AddCommGroup E] [Lattice E] : Prop where
  /-- Every sequentially order-Cauchy sequence has a sequential order limit. -/
  exists_seqOrderConverges :
    ∀ x : ℕ → E, IsSeqOrderCauchy x → ∃ c : E, SeqOrderConverges x c

/-- Every Dedekind $\sigma$-complete lattice-ordered abelian group is sequentially order
complete. -/
instance (priority := 100) instIsSeqOrderCompleteOfIsDedekindSigmaComplete
    (E : Type*) [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Order.IsDedekindSigmaComplete E] : IsSeqOrderComplete E where
  exists_seqOrderConverges x hx := by
    obtain ⟨p, hp, hc⟩ := hx
    have htail_lub : ∀ n : ℕ, ∃ u : E, IsLUB (x '' Set.Ici n) u := fun n ↦
      Order.IsDedekindSigmaComplete.exists_isLUB_of_countable
        ⟨x n, n, Set.mem_Ici.mpr le_rfl, rfl⟩
        ((Set.countable_univ.mono (Set.subset_univ _)).image x)
        ⟨x n + p n, by
          rintro _ ⟨m, hm, rfl⟩
          have h1 : x m - x n ≤ p n := (le_abs_self _).trans (hc n m n hm le_rfl)
          exact sub_le_iff_le_add'.mp h1⟩
    choose u hu using htail_lub
    have hu_anti : Antitone u := fun i j hij ↦
      (hu j).2 (fun _ ⟨m, hm, hm'⟩ ↦ (hu i).1 ⟨m, hij.trans hm, hm'⟩)
    have hneg_lub : ∃ d : E, IsLUB (Set.range fun n ↦ -u n) d :=
      Order.IsDedekindSigmaComplete.exists_isLUB_of_countable
        ⟨-u 0, 0, rfl⟩ (Set.countable_range _)
        ⟨-(x 0 - p 0), by
          rintro _ ⟨n, rfl⟩
          refine neg_le_neg ?_
          have h1 : x 0 - x n ≤ p 0 := (le_abs_self _).trans (hc 0 0 n le_rfl (Nat.zero_le n))
          exact (sub_le_comm.mp h1).trans ((hu n).1 ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩)⟩
    obtain ⟨d, hd⟩ := hneg_lub
    let c : E := -d
    have hc_glb : IsGLB (Set.range u) c := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨n, rfl⟩
        exact neg_le.mp (hd.1 ⟨n, rfl⟩)
      · intro w hw
        have hle : d ≤ -w := hd.2 (by rintro _ ⟨n, rfl⟩; exact neg_le_neg (hw ⟨n, rfl⟩))
        exact le_neg.mp hle
    refine ⟨c, p, hp, fun n ↦ sup_le ?_ ?_⟩
    · have hlb : x n - p n ∈ lowerBounds (Set.range u) := by
        rintro _ ⟨k, rfl⟩
        by_cases hkn : n ≤ k
        · have h1 : x n - x k ≤ p n := (le_abs_self _).trans (hc n n k le_rfl hkn)
          exact (sub_le_comm.mp h1).trans ((hu k).1 ⟨k, Set.mem_Ici.mpr le_rfl, rfl⟩)
        · have hle_k : k ≤ n := le_of_not_ge hkn
          have hsub : x n - p n ≤ x n := sub_le_self _ (hp.nonneg n)
          exact hsub.trans (((hu n).1 ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩).trans (hu_anti hle_k))
      exact sub_le_comm.mp (hc_glb.2 hlb)
    · have hun : u n ≤ x n + p n := (hu n).2 (by
        rintro _ ⟨m, hm, rfl⟩
        have h1 : x m - x n ≤ p n := (le_abs_self _).trans (hc n m n hm le_rfl)
        exact sub_le_iff_le_add'.mp h1)
      have hcn : c ≤ x n + p n := (hc_glb.1 ⟨n, rfl⟩).trans hun
      simpa [neg_sub] using sub_le_iff_le_add'.mpr hcn

/-- `ℚ` is not sequentially order complete (witnessed by rational approximations to
$\sqrt{2}$). -/
theorem not_isSeqOrderComplete_rat : ¬ IsSeqOrderComplete ℚ := by
  intro hcomp
  let a : ℕ → ℚ := fun n ↦ (Nat.sqrt (2 * (2 ^ n) ^ 2) : ℚ) / (2 ^ n : ℚ)
  have h2pos : ∀ n : ℕ, (0 : ℚ) < (2 ^ n : ℚ) := fun n ↦ pow_pos (by norm_num) n
  have ha_sq_le : ∀ n : ℕ, (a n) ^ 2 ≤ 2 := fun n ↦ by
    dsimp only [a]
    rw [div_pow, div_le_iff₀ (pow_pos (h2pos n) 2)]
    have hnat : (Nat.sqrt (2 * (2 ^ n) ^ 2)) ^ 2 ≤ 2 * (2 ^ n) ^ 2 := by
      rw [sq]
      exact Nat.sqrt_le (2 * (2 ^ n) ^ 2)
    exact_mod_cast hnat
  have ha_sq_gt : ∀ n : ℕ, (2 : ℚ) < (a n + 1 / (2 ^ n : ℚ)) ^ 2 := fun n ↦ by
    dsimp only [a]
    have hsum : (Nat.sqrt (2 * (2 ^ n) ^ 2) : ℚ) / (2 ^ n : ℚ) + 1 / (2 ^ n : ℚ) =
        ((Nat.sqrt (2 * (2 ^ n) ^ 2) + 1 : ℕ) : ℚ) / (2 ^ n : ℚ) := by
      push_cast; ring
    rw [hsum, div_pow, lt_div_iff₀ (pow_pos (h2pos n) 2)]
    have hnat : 2 * (2 ^ n) ^ 2 < (Nat.sqrt (2 * (2 ^ n) ^ 2) + 1) ^ 2 := by
      rw [pow_two (Nat.sqrt (2 * (2 ^ n) ^ 2) + 1)]
      exact Nat.lt_succ_sqrt (2 * (2 ^ n) ^ 2)
    exact_mod_cast hnat
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n ↦ div_nonneg (Nat.cast_nonneg _) (h2pos n).le
  have hp_down : TendstoDown (fun n : ℕ ↦ (1 : ℚ) / (2 ^ n : ℚ)) 0 := by
    refine ⟨fun i j hij ↦ one_div_le_one_div_of_le (h2pos i) (by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hij), ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩; exact one_div_nonneg.mpr (h2pos n).le
    · intro w hw
      by_contra hpos
      push Not at hpos
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / w)
      have h1 : (n : ℚ) < (2 ^ n : ℚ) := by exact_mod_cast Nat.lt_two_pow_self (n := n)
      have h2 : 1 / w < (2 ^ n : ℚ) := hn.trans h1
      have h3 : (1 : ℚ) / (2 ^ n : ℚ) < w := by
        rw [div_lt_iff₀ (h2pos n)]
        have := (div_lt_iff₀ hpos).mp h2
        linarith
      linarith [hw ⟨n, rfl⟩]
  have hcauchy : IsSeqOrderCauchy a := by
    refine ⟨fun n ↦ (1 : ℚ) / (2 ^ n : ℚ), hp_down, fun n m₁ m₂ hm₁ hm₂ ↦ ?_⟩
    have hpair : ∀ i j : ℕ, n ≤ i → n ≤ j → a i - a j ≤ 1 / (2 ^ n : ℚ) :=
      fun i j hi hj ↦ by
      have hlt : a i < a j + 1 / (2 ^ j : ℚ) := by
        by_contra hge
        push Not at hge
        have hsq : (a j + 1 / (2 ^ j : ℚ)) ^ 2 ≤ (a i) ^ 2 :=
          pow_le_pow_left₀ (add_nonneg (ha_nonneg j) (one_div_nonneg.mpr (h2pos j).le)) hge 2
        linarith [ha_sq_le i, ha_sq_gt j]
      have hdiv : (1 : ℚ) / (2 ^ j : ℚ) ≤ 1 / (2 ^ n : ℚ) := hp_down.1 hj
      linarith
    exact abs_sub_le_iff.mpr ⟨hpair m₁ m₂ hm₁ hm₂, hpair m₂ m₁ hm₂ hm₁⟩
  obtain ⟨c, p, hp, hpc⟩ := hcomp.exists_seqOrderConverges a hcauchy
  have hle_c : ∀ n : ℕ, a n ≤ c + p n := fun n ↦ by
    have := (abs_sub_le_iff.mp (hpc n)).1; linarith
  have hc_le : ∀ n : ℕ, c ≤ a n + p n := fun n ↦ by
    have := (abs_sub_le_iff.mp (hpc n)).2; linarith
  have hne : c ^ 2 ≠ 2 := by
    intro hsq
    have hrat : (c.num : ℤ) ^ 2 = 2 * (c.den : ℤ) ^ 2 := by
      have h1 : ((c.num : ℚ) / (c.den : ℚ)) ^ 2 = 2 := by rwa [Rat.num_div_den]
      have hd0 : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
      have h2 : (c.num : ℚ) ^ 2 = 2 * (c.den : ℚ) ^ 2 := by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hd0)] at h1; exact h1
      exact_mod_cast h2
    have hnat : c.num.natAbs ^ 2 = 2 * c.den ^ 2 := by
      have : ((c.num.natAbs ^ 2 : ℕ) : ℤ) = ((2 * c.den ^ 2 : ℕ) : ℤ) := by
        push_cast; rw [sq_abs]; exact hrat
      exact_mod_cast this
    have h2num : 2 ∣ c.num.natAbs := by
      have heven : Even (c.num.natAbs ^ 2) := ⟨c.den ^ 2, by omega⟩
      exact (Nat.even_pow.mp heven).1.two_dvd
    obtain ⟨k, hk⟩ := h2num
    have h2den : 2 ∣ c.den := by
      have heven : Even (c.den ^ 2) := ⟨k ^ 2, by rw [hk] at hnat; ring_nf at hnat; omega⟩
      exact (Nat.even_pow.mp heven).1.two_dvd
    have hg : 2 ∣ Nat.gcd c.num.natAbs c.den := Nat.dvd_gcd ⟨k, hk⟩ h2den
    rw [c.reduced] at hg
    omega
  have hc_nonneg : 0 ≤ c := by
    have hle0 : -c ≤ 0 := hp.2.2 <| by
      rintro _ ⟨n, rfl⟩
      linarith [ha_nonneg n, hle_c n]
    linarith
  have ha_le_two : ∀ n : ℕ, a n ≤ 2 := fun n ↦ by
    by_contra hgt
    push Not at hgt
    nlinarith [ha_sq_le n]
  have hc2 : c ≤ 2 := sub_nonpos.mp (hp.2.2 <| by
    rintro _ ⟨n, rfl⟩
    linarith [hc_le n, ha_le_two n])
  exact hne (le_antisymm (by
    have hdif : ∀ n : ℕ, c ^ 2 - 2 ≤ 4 * p n := fun n ↦ by
      have h1 : c - a n ≤ p n := by linarith [hc_le n]
      have h2 : c + a n ≤ 4 := by linarith [hc2, ha_le_two n]
      nlinarith [ha_sq_le n, ha_nonneg n, hp.nonneg n]
    have hp4 : TendstoDown (fun n : ℕ ↦ (4 : ℚ) * p n) 0 := by
      refine ⟨fun i j hij ↦ mul_le_mul_of_nonneg_left (hp.1 hij) (by norm_num),
        by rintro _ ⟨n, rfl⟩; exact mul_nonneg (by norm_num) (hp.nonneg n), fun w hw ↦ ?_⟩
      have : w / 4 ≤ 0 := hp.2.2 (by rintro _ ⟨n, rfl⟩; linarith [hw ⟨n, rfl⟩])
      linarith
    exact sub_nonpos.mp (hp4.2.2 (by rintro _ ⟨n, rfl⟩; exact hdif n))) (by
    have hdif : ∀ n : ℕ, 2 - c ^ 2 ≤ 5 * (p n + 1 / (2 ^ n : ℚ)) := fun n ↦ by
      have h1 : a n - c ≤ p n := by linarith [hle_c n]
      have hd1 : (1 : ℚ) / (2 ^ n : ℚ) ≤ 1 := by
        rw [div_le_one (h2pos n)]; exact_mod_cast Nat.one_le_two_pow
      nlinarith [ha_sq_gt n, ha_nonneg n, ha_le_two n, hc_nonneg, hc2, hp.nonneg n,
        one_div_nonneg.mpr (h2pos n).le]
    have hsum : TendstoDown (fun n : ℕ ↦ p n + 1 / (2 ^ n : ℚ)) 0 :=
      (hp.add_zero hp_down).comp_monotone_cofinal (φ := fun n : ℕ ↦ (n, n)) (fun _ _ h ↦ ⟨h, h⟩)
        (fun r ↦ ⟨max r.1 r.2, le_max_left r.1 r.2, le_max_right r.1 r.2⟩)
    have hp5 : TendstoDown (fun n : ℕ ↦ (5 : ℚ) * (p n + 1 / (2 ^ n : ℚ))) 0 := by
      refine ⟨fun i j hij ↦ mul_le_mul_of_nonneg_left (hsum.1 hij) (by norm_num),
        by rintro _ ⟨n, rfl⟩; exact mul_nonneg (by norm_num) (hsum.nonneg n), fun w hw ↦ ?_⟩
      have : w / 5 ≤ 0 := hsum.2.2 (by rintro _ ⟨n, rfl⟩; linarith [hw ⟨n, rfl⟩])
      linarith
    exact sub_nonpos.mp (hp5.2.2 (by rintro _ ⟨n, rfl⟩; exact hdif n))))

end VectorLattice

namespace Papers.arxiv_2408_03686

open VectorLattice

private lemma tendstoDown_const_zero {E : Type*} [AddCommGroup E] [Lattice E] :
    TendstoDown (fun _ : ℕ ↦ (0 : E)) 0 := by
  refine ⟨fun _ _ _ ↦ le_rfl, ?_, ?_⟩
  · rintro _ ⟨_, rfl⟩
    exact le_rfl
  · intro w hw
    exact hw ⟨0, rfl⟩

/-- Pointwise sum of two sequences decreasing to `0` decreases to `0`. -/
theorem tendstoDown_add_zero_nat {E : Type*} [AddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] {p q : ℕ → E} (hp : TendstoDown p 0) (hq : TendstoDown q 0) :
    TendstoDown (fun n ↦ p n + q n) 0 :=
  (TendstoDown.add_zero hp hq).comp_monotone_cofinal (φ := fun n : ℕ ↦ (n, n))
    (fun _ _ h ↦ ⟨h, h⟩) (fun r ↦ ⟨max r.1 r.2, le_max_left r.1 r.2, le_max_right r.1 r.2⟩)

private lemma eq_zero_of_abs_nonpos {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {x : E} (hx : |x| ≤ 0) : x = 0 :=
  le_antisymm ((le_abs_self x).trans hx) (neg_nonpos.mp ((neg_le_abs x).trans hx))

/-! ### Collective Order Convergence -/

section Defs

/-- Collective order convergence of a family of sequences `A : Set (ℕ → E)` to a limit assignment
`c : (ℕ → E) → E` ($\mathcal{A} \xrightarrow{\mathrm{c\text{-}o}} \{c_a\}_{a \in \mathcal{A}}$):
there exists a single regulating sequence `p : ℕ → E` with `p ↓ 0` such that `|a n - c a| ≤ p n`
for all `a ∈ A` and all `n : ℕ`. -/
def CollOrderConverges {E : Type*} [AddCommGroup E] [Lattice E]
    (A : Set (ℕ → E)) (c : (ℕ → E) → E) : Prop :=
  ∃ p : ℕ → E, TendstoDown p 0 ∧ ∀ a ∈ A, ∀ n : ℕ, |a n - c a| ≤ p n

/-- Definitional unfolding of `Papers.arxiv_2408_03686.CollOrderConverges`. -/
theorem collOrderConverges_def {E : Type*} [AddCommGroup E] [Lattice E]
    (A : Set (ℕ → E)) (c : (ℕ → E) → E) :
    CollOrderConverges A c =
      (∃ p : ℕ → E, TendstoDown p 0 ∧ ∀ a ∈ A, ∀ n : ℕ, |a n - c a| ≤ p n) :=
  rfl

@[simp, grind =]
theorem collOrderConverges_iff {E : Type*} [AddCommGroup E] [Lattice E]
    {A : Set (ℕ → E)} {c : (ℕ → E) → E} :
    CollOrderConverges A c ↔
      ∃ p : ℕ → E, TendstoDown p 0 ∧ ∀ a ∈ A, ∀ n : ℕ, |a n - c a| ≤ p n :=
  Iff.rfl

/-- A subset `A : Set (ℕ → E)` is *collectively order convergent* if it collectively order-converges
to some limit assignment `c : (ℕ → E) → E`. -/
def CollOrderConvergent {E : Type*} [AddCommGroup E] [Lattice E]
    (A : Set (ℕ → E)) : Prop :=
  ∃ c : (ℕ → E) → E, CollOrderConverges A c

/-- Definitional unfolding of `Papers.arxiv_2408_03686.CollOrderConvergent`. -/
theorem collOrderConvergent_def {E : Type*} [AddCommGroup E] [Lattice E]
    (A : Set (ℕ → E)) :
    CollOrderConvergent A = (∃ c : (ℕ → E) → E, CollOrderConverges A c) :=
  rfl

@[simp, grind =]
theorem collOrderConvergent_iff {E : Type*} [AddCommGroup E] [Lattice E]
    {A : Set (ℕ → E)} :
    CollOrderConvergent A ↔ ∃ c : (ℕ → E) → E, CollOrderConverges A c :=
  Iff.rfl

/-- A subset `A : Set (ℕ → E)` is *collectively order-null* if it collectively order-converges to
`0` ($\mathcal{A} \xrightarrow{\mathrm{c\text{-}o}} \{0\}_{a \in \mathcal{A}}$). -/
def CollOrderNull {E : Type*} [AddCommGroup E] [Lattice E]
    (A : Set (ℕ → E)) : Prop :=
  CollOrderConverges A (fun _ ↦ 0)

/-- Definitional unfolding of `Papers.arxiv_2408_03686.CollOrderNull`. -/
theorem collOrderNull_def {E : Type*} [AddCommGroup E] [Lattice E]
    (A : Set (ℕ → E)) :
    CollOrderNull A = CollOrderConverges A (fun _ ↦ 0) :=
  rfl

@[simp, grind =]
theorem collOrderNull_iff {E : Type*} [AddCommGroup E] [Lattice E]
    {A : Set (ℕ → E)} :
    CollOrderNull A ↔ ∃ p : ℕ → E, TendstoDown p 0 ∧ ∀ a ∈ A, ∀ n : ℕ, |a n| ≤ p n := by
  simp [CollOrderNull]

/-- Collective order convergence to `fun _ ↦ 0` is equivalent to `CollOrderNull`. -/
theorem collOrderConverges_zero_iff_collOrderNull {E : Type*} [AddCommGroup E] [Lattice E]
    {A : Set (ℕ → E)} :
    CollOrderConverges A (fun _ ↦ 0) ↔ CollOrderNull A :=
  Iff.rfl

/-- Any collectively order-convergent family is `CollOrderConvergent`. -/
theorem CollOrderConverges.collOrderConvergent {E : Type*} [AddCommGroup E] [Lattice E]
    {A : Set (ℕ → E)} {c : (ℕ → E) → E} (h : CollOrderConverges A c) :
    CollOrderConvergent A :=
  ⟨c, h⟩

/-- Every collectively order-null family is collectively order convergent. -/
theorem CollOrderNull.collOrderConvergent {E : Type*} [AddCommGroup E] [Lattice E]
    {A : Set (ℕ → E)} (h : CollOrderNull A) :
    CollOrderConvergent A :=
  ⟨fun _ ↦ 0, h⟩

/-- Monotonicity of `CollOrderConverges` in the set argument. -/
theorem CollOrderConverges.mono {E : Type*} [AddCommGroup E] [Lattice E]
    {A B : Set (ℕ → E)} {c : (ℕ → E) → E} (h : CollOrderConverges B c) (hAB : A ⊆ B) :
    CollOrderConverges A c := by
  obtain ⟨p, hp, hb⟩ := h
  exact ⟨p, hp, fun a ha n ↦ hb a (hAB ha) n⟩

/-- Monotonicity of `CollOrderConvergent` under set inclusion. -/
theorem CollOrderConvergent.mono {E : Type*} [AddCommGroup E] [Lattice E]
    {A B : Set (ℕ → E)} (h : CollOrderConvergent B) (hAB : A ⊆ B) :
    CollOrderConvergent A :=
  let ⟨c, hc⟩ := h
  ⟨c, hc.mono hAB⟩

/-- Monotonicity of `CollOrderNull` under set inclusion. -/
theorem CollOrderNull.mono {E : Type*} [AddCommGroup E] [Lattice E]
    {A B : Set (ℕ → E)} (h : CollOrderNull B) (hAB : A ⊆ B) :
    CollOrderNull A :=
  CollOrderConverges.mono h hAB

/-- Collective order convergence depends only on the values of `c` on `A`. -/
theorem CollOrderConverges.congr_on {E : Type*} [AddCommGroup E] [Lattice E]
    {A : Set (ℕ → E)} {c c' : (ℕ → E) → E} (h : CollOrderConverges A c)
    (hcc' : ∀ a ∈ A, c a = c' a) :
    CollOrderConverges A c' := by
  obtain ⟨p, hp, hb⟩ := h
  exact ⟨p, hp, fun a ha n ↦ hcc' a ha ▸ hb a ha n⟩

/-- Every member of a collectively order-convergent set sequentially order-converges to its
assigned limit. -/
theorem CollOrderConverges.seqOrderConverges {E : Type*} [AddCommGroup E] [Lattice E]
    {A : Set (ℕ → E)} {c : (ℕ → E) → E} (h : CollOrderConverges A c)
    {a : ℕ → E} (ha : a ∈ A) :
    SeqOrderConverges a (c a) := by
  obtain ⟨p, hp, hb⟩ := h
  exact ⟨p, hp, hb a ha⟩

/-- The empty family of sequences collectively order-converges to any assignment. -/
theorem collOrderConverges_empty {E : Type*} [AddCommGroup E] [Lattice E]
    (c : (ℕ → E) → E) :
    CollOrderConverges (∅ : Set (ℕ → E)) c :=
  ⟨fun _ ↦ 0, tendstoDown_const_zero, by simp⟩

/-- The empty family of sequences is collectively order-null. -/
theorem collOrderNull_empty {E : Type*} [AddCommGroup E] [Lattice E] :
    CollOrderNull (∅ : Set (ℕ → E)) :=
  collOrderConverges_empty _

/-- The empty family of sequences is collectively order convergent. -/
theorem collOrderConvergent_empty {E : Type*} [AddCommGroup E] [Lattice E] :
    CollOrderConvergent (∅ : Set (ℕ → E)) :=
  ⟨fun _ ↦ 0, collOrderConverges_empty _⟩

end Defs

/-! ### Elementary Properties of Collective Order Convergence -/

section ElementaryProperties

/-- The union of two collectively order-convergent sets of sequences is collectively order
convergent. -/
theorem CollOrderConvergent.union {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    {A B : Set (ℕ → E)} (hA : CollOrderConvergent A) (hB : CollOrderConvergent B) :
    CollOrderConvergent (A ∪ B) := by
  classical
  obtain ⟨cA, p, hp, hAp⟩ := hA
  obtain ⟨cB, q, hq, hBq⟩ := hB
  refine ⟨fun a ↦ if a ∈ A then cA a else cB a, fun n ↦ p n + q n,
    tendstoDown_add_zero_nat hp hq, fun a ha n ↦ ?_⟩
  by_cases haA : a ∈ A
  · simp only [haA, ↓reduceIte]
    exact (hAp a haA n).trans (le_add_of_nonneg_right (hq.nonneg n))
  · have haB : a ∈ B := ha.resolve_left haA
    simp only [haA, ↓reduceIte]
    exact (hBq a haB n).trans (le_add_of_nonneg_left (hp.nonneg n))

/-- The union of two collectively order-null sets of sequences is collectively order-null. -/
theorem CollOrderNull.union {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    {A B : Set (ℕ → E)} (hA : CollOrderNull A) (hB : CollOrderNull B) :
    CollOrderNull (A ∪ B) := by
  rw [collOrderNull_iff] at hA hB ⊢
  obtain ⟨p, hp, hAp⟩ := hA
  obtain ⟨q, hq, hBq⟩ := hB
  refine ⟨fun n ↦ p n + q n, tendstoDown_add_zero_nat hp hq, fun a ha n ↦ ?_⟩
  rcases ha with haA | haB
  · exact (hAp a haA n).trans (le_add_of_nonneg_right (hq.nonneg n))
  · exact (hBq a haB n).trans (le_add_of_nonneg_left (hp.nonneg n))

/-- Collective order limits of a family `A` are unique on `A`. -/
theorem CollOrderConverges.eq_on {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    {A : Set (ℕ → E)} {c c' : (ℕ → E) → E}
    (hc : CollOrderConverges A c) (hc' : CollOrderConverges A c') :
    ∀ a ∈ A, c a = c' a :=
  fun _ ha ↦ (hc.seqOrderConverges ha).unique (hc'.seqOrderConverges ha)

/-- `A` collectively order-converges to `c` if and only if the shifted family `{(a_n - c_a)}_a` is
collectively order-null. -/
theorem collOrderConverges_iff_collOrderNull_sub {E : Type*} [AddCommGroup E] [Lattice E]
    {A : Set (ℕ → E)} {c : (ℕ → E) → E} :
    CollOrderConverges A c ↔
      CollOrderNull {x : ℕ → E | ∃ a ∈ A, x = fun n ↦ a n - c a} := by
  rw [collOrderConverges_iff, collOrderNull_iff]
  refine exists_congr fun p ↦ and_congr_right fun _ ↦ ⟨fun h _ hx n ↦ ?_, fun h a ha n ↦ ?_⟩
  · rcases hx with ⟨b, hb, rfl⟩
    exact h b hb n
  · exact h (fun m ↦ a m - c a) ⟨a, ha, rfl⟩ n

/-- Fixed-limit singleton equivalence: a sequence `a` sequentially order-converges to `x` if and
only if `{a}` collectively order-converges to `fun _ ↦ x`. -/
theorem seqOrderConverges_iff_collOrderConverges_singleton {E : Type*} [AddCommGroup E] [Lattice E]
    {a : ℕ → E} {x : E} :
    SeqOrderConverges a x ↔ CollOrderConverges {a} (fun _ ↦ x) := by
  simp [seqOrderConverges_iff, CollOrderConverges]

/-- A sequence `a : ℕ → E` sequentially order-converges in `E` if and only if the singleton `{a}`
is collectively order convergent. -/
theorem exists_seqOrderConverges_iff_collOrderConvergent_singleton
    {E : Type*} [AddCommGroup E] [Lattice E] {a : ℕ → E} :
    (∃ x : E, SeqOrderConverges a x) ↔ CollOrderConvergent {a} := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun _ ↦ x, seqOrderConverges_iff_collOrderConverges_singleton.mp hx⟩
  · rintro ⟨c, hc⟩
    exact ⟨c a, hc.seqOrderConverges rfl⟩

/-- If `A` is collectively order convergent, then `|A| = {(|a_n|) : a ∈ A}` is collectively order
convergent. -/
theorem CollOrderConvergent.abs {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    {A : Set (ℕ → E)} (hA : CollOrderConvergent A) :
    CollOrderConvergent {x : ℕ → E | ∃ a ∈ A, x = fun n ↦ |a n|} := by
  classical
  obtain ⟨c, p, hp, hAp⟩ := hA
  let P : (ℕ → E) → Prop := fun x ↦ ∃ a ∈ A, x = fun n ↦ |a n|
  let lim : (ℕ → E) → E := fun x ↦ if h : P x then |c h.choose| else 0
  refine ⟨lim, p, hp, fun x hx n ↦ ?_⟩
  have hPx : P x := hx
  obtain ⟨haA, hx_eq⟩ := hPx.choose_spec
  have hlim : lim x = |c hPx.choose| := by simp [lim, hPx]
  have hxn : x n = |hPx.choose n| := congrFun hx_eq n
  rw [hlim, hxn]
  exact (abs_abs_sub_abs_le _ _).trans (hAp hPx.choose haA n)

/-- Pointwise modulus preserves `CollOrderNull`. -/
theorem CollOrderNull.abs {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    {A : Set (ℕ → E)} (hA : CollOrderNull A) :
    CollOrderNull {x : ℕ → E | ∃ a ∈ A, x = fun n ↦ |a n|} := by
  rw [collOrderNull_iff] at hA ⊢
  obtain ⟨p, hp, hAp⟩ := hA
  refine ⟨p, hp, fun x hx n ↦ ?_⟩
  rcases hx with ⟨a, ha, rfl⟩
  dsimp only
  rw [abs_of_nonneg (abs_nonneg (a n))]
  exact hAp a ha n

/-- For collectively order-convergent sets `A, B` in a real vector lattice and scalars `α, β : ℝ`,
the Minkowski linear combination `α • A + β • B = {(α • a_n + β • b_n) : a ∈ A, b ∈ B}` is
collectively order convergent. -/
theorem CollOrderConvergent.smul_add_smul {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
    {A B : Set (ℕ → E)} (hA : CollOrderConvergent A) (hB : CollOrderConvergent B)
    (α β : ℝ) :
    CollOrderConvergent {x : ℕ → E | ∃ a ∈ A, ∃ b ∈ B, x = α • a + β • b} := by
  classical
  obtain ⟨cA, p, hp, hAp⟩ := hA
  obtain ⟨cB, q, hq, hBq⟩ := hB
  let r : ℕ → E := fun n ↦ |α| • p n + |β| • q n
  have hr : TendstoDown r 0 :=
    tendstoDown_add_zero_nat (hp.smul_zero_of_nonneg (abs_nonneg α))
      (hq.smul_zero_of_nonneg (abs_nonneg β))
  let P : (ℕ → E) → Prop := fun x ↦ ∃ a ∈ A, ∃ b ∈ B, x = α • a + β • b
  let lim : (ℕ → E) → E := fun x ↦
    if h : P x then α • cA h.choose + β • cB h.choose_spec.2.choose else 0
  refine ⟨lim, r, hr, fun x hx n ↦ ?_⟩
  have hPx : P x := hx
  let a := hPx.choose
  have haA : a ∈ A := hPx.choose_spec.1
  let b := hPx.choose_spec.2.choose
  have hbB : b ∈ B := hPx.choose_spec.2.choose_spec.1
  have hx_eq : x = α • a + β • b := hPx.choose_spec.2.choose_spec.2
  have hlim : lim x = α • cA a + β • cB b := by simp [lim, hPx, a, b]
  have hxn : x n = α • a n + β • b n := congrFun hx_eq n
  rw [hlim, hxn]
  calc |(α • a n + β • b n) - (α • cA a + β • cB b)|
      = |(α • (a n - cA a)) + (β • (b n - cB b))| := by
        rw [smul_sub, smul_sub]
        abel_nf
    _ ≤ |α • (a n - cA a)| + |β • (b n - cB b)| := abs_add_le _ _
    _ = |α| • |a n - cA a| + |β| • |b n - cB b| := by
        rw [VectorLattice.abs_smul, VectorLattice.abs_smul]
    _ ≤ |α| • p n + |β| • q n :=
        add_le_add (smul_le_smul_of_nonneg_left (hAp a haA n) (abs_nonneg α))
          (smul_le_smul_of_nonneg_left (hBq b hbB n) (abs_nonneg β))

/-- Linear combinations of collectively order-null sets are collectively order-null. -/
theorem CollOrderNull.smul_add_smul {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
    {A B : Set (ℕ → E)} (hA : CollOrderNull A) (hB : CollOrderNull B) (α β : ℝ) :
    CollOrderNull {x : ℕ → E | ∃ a ∈ A, ∃ b ∈ B, x = α • a + β • b} := by
  rw [collOrderNull_iff] at hA hB ⊢
  obtain ⟨p, hp, hAp⟩ := hA
  obtain ⟨q, hq, hBq⟩ := hB
  refine ⟨fun n ↦ |α| • p n + |β| • q n,
    tendstoDown_add_zero_nat (hp.smul_zero_of_nonneg (abs_nonneg α))
      (hq.smul_zero_of_nonneg (abs_nonneg β)),
    fun x hx n ↦ ?_⟩
  rcases hx with ⟨a, haA, b, hbB, rfl⟩
  change |α • a n + β • b n| ≤ |α| • p n + |β| • q n
  calc |α • a n + β • b n| ≤ |α • a n| + |β • b n| := abs_add_le _ _
    _ = |α| • |a n| + |β| • |b n| := by rw [VectorLattice.abs_smul, VectorLattice.abs_smul]
    _ ≤ |α| • p n + |β| • q n :=
        add_le_add (smul_le_smul_of_nonneg_left (hAp a haA n) (abs_nonneg α))
          (smul_le_smul_of_nonneg_left (hBq b hbB n) (abs_nonneg β))

private lemma abs_finset_sum_le {ι E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    (s : Finset ι) (f : ι → E) : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

/-- The convex hull `convexHull ℝ A` of a collectively order-convergent subset `A` of `E^ℕ` is
collectively order convergent. -/
theorem CollOrderConvergent.convexHull {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
    {A : Set (ℕ → E)} (hA : CollOrderConvergent A) :
    CollOrderConvergent (_root_.convexHull ℝ A) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | _
  · simpa using collOrderConvergent_empty (E := E)
  obtain ⟨c, p, hp, hAp⟩ := hA
  let P : (ℕ → E) → Prop := fun x ↦
    ∃ (ι : Type _) (t : Finset ι) (w : ι → ℝ) (z : ι → ℕ → E),
      (∀ i ∈ t, 0 ≤ w i) ∧ ∑ i ∈ t, w i = 1 ∧ (∀ i ∈ t, z i ∈ A) ∧ t.centerMass w z = x
  have hmem_iff : ∀ x : ℕ → E, x ∈ _root_.convexHull ℝ A ↔ P x := by
    intro x
    rw [convexHull_eq]
    rfl
  let lim : (ℕ → E) → E := fun x ↦
    if h : P x then
      let t := h.choose_spec.choose
      let w := h.choose_spec.choose_spec.choose
      let z := h.choose_spec.choose_spec.choose_spec.choose
      ∑ i ∈ t, w i • c (z i)
    else 0
  refine ⟨lim, p, hp, fun x hx n ↦ ?_⟩
  have hPx : P x := (hmem_iff x).mp hx
  let t := hPx.choose_spec.choose
  let w := hPx.choose_spec.choose_spec.choose
  let z := hPx.choose_spec.choose_spec.choose_spec.choose
  obtain ⟨hw0, hw1, hzA, hcm⟩ := hPx.choose_spec.choose_spec.choose_spec.choose_spec
  have hlim : lim x = ∑ i ∈ t, w i • c (z i) := by
    dsimp only [lim, t, w, z]
    split_ifs
    rfl
  have hx_sum : x = ∑ i ∈ t, w i • z i :=
    hcm.symm.trans (Finset.centerMass_eq_of_sum_1 t z hw1)
  have hx_eval : x n = ∑ i ∈ t, w i • z i n :=
    (congrFun hx_sum n).trans (by rw [Finset.sum_apply]; rfl)
  rw [hlim, hx_eval, ← Finset.sum_sub_distrib]
  calc |∑ i ∈ t, (w i • z i n - w i • c (z i))|
      ≤ ∑ i ∈ t, |w i • z i n - w i • c (z i)| := abs_finset_sum_le t _
    _ ≤ ∑ i ∈ t, w i • p n := Finset.sum_le_sum fun i hi ↦ by
        rw [← smul_sub, VectorLattice.abs_smul, abs_of_nonneg (hw0 i hi)]
        exact smul_le_smul_of_nonneg_left (hAp (z i) (hzA i hi) n) (hw0 i hi)
    _ = (∑ i ∈ t, w i) • p n := Finset.sum_smul.symm
    _ = p n := by rw [hw1, one_smul]

/-- The convex hull of a collectively order-null set is collectively order-null. -/
theorem CollOrderNull.convexHull {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
    {A : Set (ℕ → E)} (hA : CollOrderNull A) :
    CollOrderNull (_root_.convexHull ℝ A) := by
  rw [collOrderNull_iff] at hA ⊢
  obtain ⟨p, hp, hAp⟩ := hA
  refine ⟨p, hp, fun x hx n ↦ ?_⟩
  rw [convexHull_eq] at hx
  obtain ⟨ι, t, w, z, hw0, hw1, hzA, hcm⟩ := hx
  have hx_sum : x = ∑ i ∈ t, w i • z i :=
    hcm.symm.trans (Finset.centerMass_eq_of_sum_1 t z hw1)
  have hx_eval : x n = ∑ i ∈ t, w i • z i n :=
    (congrFun hx_sum n).trans (by rw [Finset.sum_apply]; rfl)
  rw [hx_eval]
  calc |∑ i ∈ t, w i • z i n|
      ≤ ∑ i ∈ t, |w i • z i n| := abs_finset_sum_le t _
    _ ≤ ∑ i ∈ t, w i • p n := Finset.sum_le_sum fun i hi ↦ by
        rw [VectorLattice.abs_smul, abs_of_nonneg (hw0 i hi)]
        exact smul_le_smul_of_nonneg_left (hAp (z i) (hzA i hi) n) (hw0 i hi)
    _ = (∑ i ∈ t, w i) • p n := Finset.sum_smul.symm
    _ = p n := by rw [hw1, one_smul]

end ElementaryProperties

/-! ### Counterexample Remarks Following Proposition 1 (`lines 317--329`) -/

section CounterexampleRemarks

/-- The solid hull $\mathrm{sol}(\mathcal{A}) = \{y \in E^{\mathbb{N}} :
\exists a \in \mathcal{A},\, \forall n,\, |y_n| \le |a_n|\}$ of a subset `A : Set (ℕ → E)` in
`E^ℕ`. -/
def seqSolidHull {E : Type*} [AddCommGroup E] [Lattice E] (A : Set (ℕ → E)) : Set (ℕ → E) :=
  {y : ℕ → E | ∃ a ∈ A, ∀ n : ℕ, |y n| ≤ |a n|}

/-- Definitional unfolding of `Papers.arxiv_2408_03686.seqSolidHull`. -/
theorem seqSolidHull_def {E : Type*} [AddCommGroup E] [Lattice E] (A : Set (ℕ → E)) :
    seqSolidHull A = {y : ℕ → E | ∃ a ∈ A, ∀ n : ℕ, |y n| ≤ |a n|} :=
  rfl

@[simp, grind =]
theorem mem_seqSolidHull_iff {E : Type*} [AddCommGroup E] [Lattice E]
    {A : Set (ℕ → E)} {y : ℕ → E} :
    y ∈ seqSolidHull A ↔ ∃ a ∈ A, ∀ n : ℕ, |y n| ≤ |a n| :=
  Iff.rfl

/-- Every set of sequences is contained in its solid hull. -/
theorem subset_seqSolidHull {E : Type*} [AddCommGroup E] [Lattice E] (A : Set (ℕ → E)) :
    A ⊆ seqSolidHull A :=
  fun a ha ↦ ⟨a, ha, fun _ ↦ le_rfl⟩

/-- The alternating `{0, 1}` coefficient sequence `n ↦ (1 + (-1)^n) / 2`. -/
noncomputable def paritySeq (n : ℕ) : ℝ :=
  (1 + (-1 : ℝ) ^ n) / 2

/-- Definitional unfolding of `Papers.arxiv_2408_03686.paritySeq`. -/
theorem paritySeq_def (n : ℕ) : paritySeq n = (1 + (-1 : ℝ) ^ n) / 2 :=
  rfl

@[simp]
theorem paritySeq_even (k : ℕ) : paritySeq (2 * k) = 1 := by
  rw [paritySeq_def, pow_mul, neg_one_sq, one_pow]
  norm_num

@[simp]
theorem paritySeq_odd (k : ℕ) : paritySeq (2 * k + 1) = 0 := by
  rw [paritySeq_def, pow_succ, pow_mul, neg_one_sq, one_pow]
  norm_num

/-- For any `x : E` in a real vector lattice, `n ↦ paritySeq n • x` belongs to the solid hull of the
constant-`x` singleton `{fun _ ↦ x}`. -/
theorem paritySeq_smul_mem_seqSolidHull_const {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] (x : E) :
    (fun n : ℕ ↦ paritySeq n • x) ∈ seqSolidHull {fun _ : ℕ ↦ x} := by
  refine ⟨fun _ ↦ x, rfl, fun n ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩ <;> simp

/-- For any nonzero `x ≠ 0` in a real vector lattice, `n ↦ paritySeq n • x` does not sequentially
order-converge to any `c : E`. -/
theorem not_seqOrderConverges_paritySeq_smul {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {x : E} (hx : x ≠ 0) (c : E) :
    ¬ SeqOrderConverges (fun n : ℕ ↦ paritySeq n • x) c := by
  rintro ⟨p, hp, hbound⟩
  have hle : ∀ k : ℕ, |x| ≤ (2 : ℝ) • p (2 * k + 1) := fun k ↦ by
    have h1 : |c| ≤ p (2 * k + 1) := by
      have hodd := hbound (2 * k + 1)
      simpa [paritySeq_odd, abs_neg] using hodd
    have h2 : |x - c| ≤ p (2 * (k + 1)) := by
      have heven := hbound (2 * (k + 1))
      simpa [paritySeq_even] using heven
    have h2' : |x - c| ≤ p (2 * k + 1) := h2.trans (hp.antitone (by omega))
    calc |x| = |(x - c) + c| := by abel_nf
      _ ≤ |x - c| + |c| := abs_add_le _ _
      _ ≤ p (2 * k + 1) + p (2 * k + 1) := add_le_add h2' h1
      _ = (2 : ℝ) • p (2 * k + 1) := (two_smul ℝ _).symm
  have h2p : TendstoDown (fun n : ℕ ↦ (2 : ℝ) • p n) 0 :=
    hp.smul_zero_of_nonneg (by norm_num)
  have hodd_cof : TendstoDown (fun k : ℕ ↦ (2 : ℝ) • p (2 * k + 1)) 0 :=
    h2p.comp_monotone_cofinal (fun i j hij ↦ by omega) (fun i ↦ ⟨i, by omega⟩)
  have hx0 : |x| ≤ 0 := hodd_cof.isGLB.2 (by rintro _ ⟨k, rfl⟩; exact hle k)
  exact hx (eq_zero_of_abs_nonpos hx0)

/-- For every nonzero element `x ≠ 0` of a real vector lattice `E`, `{fun _ ↦ x}` is
collectively order convergent whereas its solid hull `seqSolidHull {fun _ ↦ x}` is not
collectively order convergent. -/
theorem not_collOrderConvergent_seqSolidHull_const {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {x : E} (hx : x ≠ 0) :
    CollOrderConvergent ({fun _ : ℕ ↦ x} : Set (ℕ → E)) ∧
      ¬ CollOrderConvergent (seqSolidHull ({fun _ : ℕ ↦ x} : Set (ℕ → E))) := by
  refine ⟨(exists_seqOrderConverges_iff_collOrderConvergent_singleton).mp
    ⟨x, seqOrderConverges_const x⟩, fun hsol ↦ ?_⟩
  obtain ⟨c, hc⟩ := hsol
  exact not_seqOrderConverges_paritySeq_smul hx (c fun n ↦ paritySeq n • x)
    (hc.seqOrderConverges (paritySeq_smul_mem_seqSolidHull_const x))

/-- On any nontrivial real vector lattice `E`, passing to `seqSolidHull` fails to preserve
`CollOrderConvergent`. -/
theorem exists_collOrderConvergent_not_seqSolidHull {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [Nontrivial E] :
    ∃ A : Set (ℕ → E), CollOrderConvergent A ∧ ¬ CollOrderConvergent (seqSolidHull A) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact ⟨{fun _ ↦ x}, (not_collOrderConvergent_seqSolidHull_const hx).1,
    (not_collOrderConvergent_seqSolidHull_const hx).2⟩

/-- In an Archimedean real vector lattice `E`, for any sequence `a : ℕ → E` possessing at least
one nonzero term (`∃ k, a k ≠ 0`), the scalar-multiples family `{(r • a_n)_n : r ∈ ℝ}` is not
collectively order-null (even when `a` itself order-converges to `0`). -/
theorem not_collOrderNull_smul_orbit {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
    {a : ℕ → E} (hne : ∃ k : ℕ, a k ≠ 0) :
    ¬ CollOrderNull {y : ℕ → E | ∃ r : ℝ, y = fun n ↦ r • a n} := by
  obtain ⟨k, hak⟩ := hne
  rw [collOrderNull_iff]
  rintro ⟨p, hp, hbound⟩
  have hnsmul : ∀ m : ℕ, m • |a k| ≤ p k := fun m ↦ by
    have hm := hbound (fun n ↦ (m : ℝ) • a n) ⟨m, rfl⟩ k
    rw [VectorLattice.abs_smul, abs_of_nonneg (Nat.cast_nonneg m), Nat.cast_smul_eq_nsmul] at hm
    exact hm
  have hzero : |a k| = 0 :=
    IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (abs_nonneg (a k)) (hp.nonneg k) hnsmul
  exact hak (eq_zero_of_abs_nonpos hzero.le)

/-- In an Archimedean real vector lattice `E`, if `SeqOrderConverges a 0` and `∃ k, a k ≠ 0`, then
`{(r • a_n)_n : r ∈ ℝ}` is not even collectively order convergent (since each `r • a` has unique
order limit `0`). -/
theorem not_collOrderConvergent_smul_orbit {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
    {a : ℕ → E} (ha0 : SeqOrderConverges a 0) (hne : ∃ k : ℕ, a k ≠ 0) :
    ¬ CollOrderConvergent {y : ℕ → E | ∃ r : ℝ, y = fun n ↦ r • a n} := by
  rintro ⟨c, hc⟩
  refine not_collOrderNull_smul_orbit hne (hc.congr_on fun y ⟨r, hr⟩ ↦ ?_)
  subst hr
  have hlim0 : SeqOrderConverges (fun n ↦ r • a n) 0 := by
    simpa only [smul_zero] using ha0.smul r
  exact (hc.seqOrderConverges ⟨r, rfl⟩).unique hlim0

end CounterexampleRemarks


/-- Nonnegative real scalar multiplication is monotone on the lexicographic plane `ℝ ×ₗ ℝ`. -/
scoped instance instPosSMulMonoRealLexProd : PosSMulMono ℝ (ℝ ×ₗ ℝ) where
  smul_le_smul_of_nonneg_left r hr x y hxy := by
    rcases hr.eq_or_lt with rfl | hrpos
    · simp
    · have hxy' : toLex (ofLex x) ≤ toLex (ofLex y) := hxy
      rw [Prod.Lex.toLex_le_toLex] at hxy'
      change toLex (r * (ofLex x).1, r * (ofLex x).2) ≤ toLex (r * (ofLex y).1, r * (ofLex y).2)
      rw [Prod.Lex.toLex_le_toLex]
      rcases hxy' with hlt | ⟨heq, hle⟩
      · exact Or.inl (mul_lt_mul_of_pos_left hlt hrpos)
      · exact Or.inr ⟨congrArg (r * ·) heq, mul_le_mul_of_nonneg_left hle hrpos.le⟩


section CounterexampleRemarks

section

open scoped Papers.arxiv_2408_03686

/-- Sharpness of the Archimedean hypothesis for scalar-orbit divergence: in the non-Archimedean
real vector lattice `ℝ ×ₗ ℝ`, the sequence `a_0 = (0, 1)` and `a_{n+1} = 0` sequentially
order-converges to `0` and has `a_0 ≠ 0`, yet its entire scalar orbit `{(r • a_n)_n : r ∈ ℝ}` is
collectively order-null (regulated by `p_0 = (1, 0)` and `p_{n+1} = 0`). -/
theorem collOrderNull_smul_orbit_realLexProd :
    let a : ℕ → ℝ ×ₗ ℝ := fun n ↦ if n = 0 then toLex (0, 1) else 0
    SeqOrderConverges a 0 ∧ a 0 ≠ 0 ∧
      CollOrderNull {y : ℕ → ℝ ×ₗ ℝ | ∃ r : ℝ, y = fun n ↦ r • a n} := by
  intro a
  let p : ℕ → ℝ ×ₗ ℝ := fun n ↦ if n = 0 then toLex (1, 0) else 0
  have hp0_nonneg : (0 : ℝ ×ₗ ℝ) ≤ toLex (1, 0) :=
    Prod.Lex.toLex_le_toLex.mpr (Or.inl zero_lt_one)
  have hp : TendstoDown p 0 := by
    refine ⟨fun m n hmn ↦ ?_, ?_, ?_⟩
    · cases m with
      | zero =>
        cases n with
        | zero => exact le_rfl
        | succ _ => exact hp0_nonneg
      | succ _ =>
        cases n with
        | zero => omega
        | succ _ => exact le_rfl
    · rintro _ ⟨n, rfl⟩
      cases n with
      | zero => exact hp0_nonneg
      | succ _ => exact le_rfl
    · intro w hw
      simpa [p] using hw ⟨1, rfl⟩
  have hcoll : CollOrderNull {y : ℕ → ℝ ×ₗ ℝ | ∃ r : ℝ, y = fun n ↦ r • a n} := by
    rw [collOrderNull_iff]
    refine ⟨p, hp, fun y hy n ↦ ?_⟩
    rcases hy with ⟨r, rfl⟩
    dsimp only
    cases n with
    | zero =>
      have ha0_abs : |r • a 0| = toLex (0, |r|) := by
        rw [VectorLattice.abs_smul]
        have ha0_pos : (0 : ℝ ×ₗ ℝ) ≤ a 0 :=
          Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, zero_le_one⟩)
        rw [abs_of_nonneg ha0_pos]
        change toLex (|r| * 0, |r| * 1) = toLex (0, |r|)
        simp
      rw [ha0_abs]
      exact Prod.Lex.toLex_le_toLex.mpr (Or.inl zero_lt_one)
    | succ m =>
      simp [a, p]
  refine ⟨?_, ?_, hcoll⟩
  · have hmem : a ∈ {y : ℕ → ℝ ×ₗ ℝ | ∃ r : ℝ, y = fun n ↦ r • a n} :=
      ⟨1, by ext n; simp⟩
    exact hcoll.seqOrderConverges hmem
  · intro h0
    have h2 := congrArg (fun z : ℝ ×ₗ ℝ ↦ (ofLex z).2) h0
    simp [a] at h2

end

/-- The `k`-th Kronecker-delta sequence `n ↦ δ_k^n` in `ℝ^ℕ`. -/
def kroneckerSeq (k n : ℕ) : ℝ :=
  if n = k then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2408_03686.kroneckerSeq`. -/
theorem kroneckerSeq_def (k n : ℕ) : kroneckerSeq k n = if n = k then 1 else 0 :=
  rfl

@[simp]
theorem kroneckerSeq_self (k : ℕ) : kroneckerSeq k k = 1 := by
  simp [kroneckerSeq]

theorem kroneckerSeq_of_ne {k n : ℕ} (h : n ≠ k) : kroneckerSeq k n = 0 := by
  simp [kroneckerSeq, h]

/-- Each individual Kronecker-delta sequence `kroneckerSeq k` sequentially order-converges to `0`
in `ℝ`. -/
theorem seqOrderConverges_kroneckerSeq (k : ℕ) :
    SeqOrderConverges (kroneckerSeq k) 0 := by
  refine (seqOrderConverges_iff_strongOrderTendsto).mpr
    ⟨fun _ ↦ 0, tendstoDown_const_zero, k + 1, fun n hn ↦ ?_⟩
  have hne : n ≠ k := by omega
  simp [kroneckerSeq_of_ne hne]

/-- The family `{kroneckerSeq k : k ∈ ℕ}` of order-null real sequences is not collectively
order-null. -/
theorem not_collOrderNull_range_kroneckerSeq :
    ¬ CollOrderNull (Set.range kroneckerSeq) := by
  rw [collOrderNull_iff]
  rintro ⟨p, hp, hbound⟩
  have hp1 : ∀ n : ℕ, (1 : ℝ) ≤ p n := fun n ↦ by
    simpa [kroneckerSeq_self] using hbound (kroneckerSeq n) ⟨n, rfl⟩ n
  have h10 : (1 : ℝ) ≤ 0 := hp.isGLB.2 (by rintro _ ⟨n, rfl⟩; exact hp1 n)
  linarith

/-- The family `{kroneckerSeq k : k ∈ ℕ}` is not collectively order convergent. -/
theorem not_collOrderConvergent_range_kroneckerSeq :
    ¬ CollOrderConvergent (Set.range kroneckerSeq) := by
  rintro ⟨c, hc⟩
  refine not_collOrderNull_range_kroneckerSeq (hc.congr_on fun a ha ↦ ?_)
  rcases ha with ⟨k, rfl⟩
  exact (hc.seqOrderConverges ⟨k, rfl⟩).unique (seqOrderConverges_kroneckerSeq k)

end CounterexampleRemarks

/-! ### Collective Order-Cauchy Sets and Sequential Collective Order Completeness
(`\label{COCompleteS}` and `\label{elem complete}`) -/

section Completeness

/-- A subset `A : Set (ℕ → E)` is *collectively order-Cauchy* if there exists `p : ℕ → E` with
`p ↓ 0` such that `|a m₁ - a m₂| ≤ p n` for all `a ∈ A` whenever `n ≤ m₁` and `n ≤ m₂`. -/
def IsCollOrderCauchy {E : Type*} [AddCommGroup E] [Lattice E] (A : Set (ℕ → E)) : Prop :=
  ∃ p : ℕ → E, TendstoDown p 0 ∧
    ∀ a ∈ A, ∀ n m₁ m₂ : ℕ, n ≤ m₁ → n ≤ m₂ → |a m₁ - a m₂| ≤ p n

/-- Definitional unfolding of `Papers.arxiv_2408_03686.IsCollOrderCauchy`. -/
theorem isCollOrderCauchy_def {E : Type*} [AddCommGroup E] [Lattice E] (A : Set (ℕ → E)) :
    IsCollOrderCauchy A =
      (∃ p : ℕ → E, TendstoDown p 0 ∧
        ∀ a ∈ A, ∀ n m₁ m₂ : ℕ, n ≤ m₁ → n ≤ m₂ → |a m₁ - a m₂| ≤ p n) :=
  rfl

@[simp, grind =]
theorem isCollOrderCauchy_iff {E : Type*} [AddCommGroup E] [Lattice E] {A : Set (ℕ → E)} :
    IsCollOrderCauchy A ↔
      ∃ p : ℕ → E, TendstoDown p 0 ∧
        ∀ a ∈ A, ∀ n m₁ m₂ : ℕ, n ≤ m₁ → n ≤ m₂ → |a m₁ - a m₂| ≤ p n :=
  Iff.rfl

/-- A lattice-ordered abelian group `E` is *sequentially collectively order complete* if every
collectively order-Cauchy subset of `E^ℕ` is collectively order convergent. -/
class IsSeqCollOrderComplete (E : Type*) [AddCommGroup E] [Lattice E] : Prop where
  /-- Every collectively order-Cauchy family of sequences in `E` is collectively order convergent.
  -/
  collOrderConvergent_of_isCollOrderCauchy :
    ∀ ⦃A : Set (ℕ → E)⦄, IsCollOrderCauchy A → CollOrderConvergent A

/-- Definitional unfolding of `Papers.arxiv_2408_03686.IsSeqCollOrderComplete`. -/
theorem isSeqCollOrderComplete_def (E : Type*) [AddCommGroup E] [Lattice E] :
    IsSeqCollOrderComplete E =
      (∀ ⦃A : Set (ℕ → E)⦄, IsCollOrderCauchy A → CollOrderConvergent A) :=
  propext ⟨fun h ↦ h.collOrderConvergent_of_isCollOrderCauchy, fun h ↦ ⟨h⟩⟩

@[simp, grind =]
theorem isSeqCollOrderComplete_iff {E : Type*} [AddCommGroup E] [Lattice E] :
    IsSeqCollOrderComplete E ↔
      ∀ ⦃A : Set (ℕ → E)⦄, IsCollOrderCauchy A → CollOrderConvergent A :=
  ⟨fun h ↦ h.collOrderConvergent_of_isCollOrderCauchy, fun h ↦ ⟨h⟩⟩

/-- Monotonicity of `IsCollOrderCauchy` under set inclusion. -/
theorem IsCollOrderCauchy.mono {E : Type*} [AddCommGroup E] [Lattice E]
    {A B : Set (ℕ → E)} (h : IsCollOrderCauchy B) (hAB : A ⊆ B) :
    IsCollOrderCauchy A := by
  obtain ⟨p, hp, hb⟩ := h
  exact ⟨p, hp, fun a ha ↦ hb a (hAB ha)⟩

/-- Every empty family of sequences is collectively order-Cauchy. -/
theorem isCollOrderCauchy_empty {E : Type*} [AddCommGroup E] [Lattice E] :
    IsCollOrderCauchy (∅ : Set (ℕ → E)) :=
  ⟨fun _ ↦ 0, tendstoDown_const_zero, by simp⟩

/-- Singleton equivalence between `IsSeqOrderCauchy` and `IsCollOrderCauchy`. -/
theorem isSeqOrderCauchy_iff_isCollOrderCauchy_singleton {E : Type*} [AddCommGroup E] [Lattice E]
    {x : ℕ → E} :
    IsSeqOrderCauchy x ↔ IsCollOrderCauchy {x} := by
  simp [isSeqOrderCauchy_iff, IsCollOrderCauchy]

/-- Every collectively order-convergent subset of `E^ℕ` is collectively order-Cauchy. -/
theorem CollOrderConvergent.isCollOrderCauchy {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {A : Set (ℕ → E)} (hA : CollOrderConvergent A) :
    IsCollOrderCauchy A := by
  obtain ⟨c, p, hp, hb⟩ := hA
  refine ⟨fun n ↦ p n + p n, tendstoDown_add_zero_nat hp hp, fun a ha n m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  calc |a m₁ - a m₂| = |(a m₁ - c a) + (c a - a m₂)| := by abel_nf
    _ ≤ |a m₁ - c a| + |c a - a m₂| := abs_add_le _ _
    _ = |a m₁ - c a| + |a m₂ - c a| := by rw [abs_sub_comm (c a) (a m₂)]
    _ ≤ p m₁ + p m₂ := add_le_add (hb a ha m₁) (hb a ha m₂)
    _ ≤ p n + p n := add_le_add (hp.antitone hm₁) (hp.antitone hm₂)

/-- Union of two collectively order-Cauchy sets is collectively order-Cauchy. -/
theorem IsCollOrderCauchy.union {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    {A B : Set (ℕ → E)} (hA : IsCollOrderCauchy A) (hB : IsCollOrderCauchy B) :
    IsCollOrderCauchy (A ∪ B) := by
  obtain ⟨p, hp, hAp⟩ := hA
  obtain ⟨q, hq, hBq⟩ := hB
  refine ⟨fun n ↦ p n + q n, tendstoDown_add_zero_nat hp hq, fun a ha n m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  rcases ha with haA | haB
  · exact (hAp a haA n m₁ m₂ hm₁ hm₂).trans (le_add_of_nonneg_right (hq.nonneg n))
  · exact (hBq a haB n m₁ m₂ hm₁ hm₂).trans (le_add_of_nonneg_left (hp.nonneg n))

/-- Order-limit bound: if `SeqOrderConverges x c` and `|x n - x m| ≤ b` for all `m ≥ n`, then
`|x n - c| ≤ b`. -/
theorem SeqOrderConverges.abs_sub_le_of_forall_ge {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {x : ℕ → E} {c b : E} {n : ℕ}
    (hx : SeqOrderConverges x c) (h : ∀ m ≥ n, |x n - x m| ≤ b) :
    |x n - c| ≤ b := by
  obtain ⟨q, hq, hxq⟩ := hx
  have hle_q : ∀ k : ℕ, |x n - c| - b ≤ q k := fun k ↦ by
    let m : ℕ := max n k
    have hnm : n ≤ m := le_max_left n k
    have hkm : k ≤ m := le_max_right n k
    have htri : |x n - c| ≤ |x n - x m| + |x m - c| := by
      calc |x n - c| = |(x n - x m) + (x m - c)| := by abel_nf
        _ ≤ |x n - x m| + |x m - c| := abs_add_le _ _
    calc |x n - c| - b
        ≤ (|x n - x m| + |x m - c|) - b := sub_le_sub_right htri b
      _ ≤ (b + q m) - b := sub_le_sub_right (add_le_add (h m hnm) (hxq m)) b
      _ = q m := add_sub_cancel_left b (q m)
      _ ≤ q k := hq.antitone hkm
  exact sub_nonpos.mp (hq.isGLB.2 (by rintro _ ⟨k, rfl⟩; exact hle_q k))

/-- In any lattice-ordered abelian group `E`, the four sequential completeness conditions
(coordinatewise order-Cauchy convergence with shared regulator, collective order-Cauchy
convergence with shared regulator, sequential collective order completeness, and sequential
order completeness) are equivalent. -/
theorem isSeqOrderComplete_tfae (E : Type*) [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] :
    List.TFAE
      [ ∀ (x p : ℕ → E), TendstoDown p 0 →
          (∀ n m₁ m₂ : ℕ, n ≤ m₁ → n ≤ m₂ → |x m₁ - x m₂| ≤ p n) →
          ∃ c : E, ∀ n : ℕ, |x n - c| ≤ p n,
        ∀ (A : Set (ℕ → E)) (p : ℕ → E), TendstoDown p 0 →
          (∀ a ∈ A, ∀ n m₁ m₂ : ℕ, n ≤ m₁ → n ≤ m₂ → |a m₁ - a m₂| ≤ p n) →
          ∃ c : (ℕ → E) → E, ∀ a ∈ A, ∀ n : ℕ, |a n - c a| ≤ p n,
        IsSeqCollOrderComplete E,
        IsSeqOrderComplete E ] := by
  tfae_have 1 → 2 := by
    intro h1 A p hp hcauchy
    classical
    let c : (ℕ → E) → E := fun a ↦
      if ha : a ∈ A then (h1 a p hp (hcauchy a ha)).choose else 0
    refine ⟨c, fun a ha n ↦ ?_⟩
    have hc_eq : c a = (h1 a p hp (hcauchy a ha)).choose := by simp [c, ha]
    rw [hc_eq]
    exact (h1 a p hp (hcauchy a ha)).choose_spec n
  tfae_have 2 → 3 := by
    intro h2
    refine ⟨fun A ⟨p, hp, hcauchy⟩ ↦ ?_⟩
    obtain ⟨c, hc⟩ := h2 A p hp hcauchy
    exact ⟨c, p, hp, hc⟩
  tfae_have 3 → 4 := by
    intro h3
    refine ⟨fun x hx ↦ ?_⟩
    have hcoll : CollOrderConvergent ({x} : Set (ℕ → E)) :=
      h3.collOrderConvergent_of_isCollOrderCauchy
        (isSeqOrderCauchy_iff_isCollOrderCauchy_singleton.mp hx)
    exact exists_seqOrderConverges_iff_collOrderConvergent_singleton.mpr hcoll
  tfae_have 4 → 1 := by
    intro h4 x p hp hcauchy
    obtain ⟨c, hc⟩ := h4.exists_seqOrderConverges x ⟨p, hp, hcauchy⟩
    exact ⟨c, fun n ↦
      SeqOrderConverges.abs_sub_le_of_forall_ge hc fun m hm ↦ hcauchy n n m le_rfl hm⟩
  tfae_finish

/-- Equivalence between sequential collective order completeness and sequential order
completeness. -/
theorem isSeqCollOrderComplete_iff_isSeqOrderComplete
    (E : Type*) [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] :
    IsSeqCollOrderComplete E ↔ IsSeqOrderComplete E :=
  (isSeqOrderComplete_tfae E).out 3 4

/-- Every sequentially order complete lattice-ordered abelian group is sequentially collectively
order complete. -/
instance (priority := 100) instIsSeqCollOrderCompleteOfIsSeqOrderComplete
    (E : Type*) [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [IsSeqOrderComplete E] :
    IsSeqCollOrderComplete E :=
  (isSeqCollOrderComplete_iff_isSeqOrderComplete E).mpr inferInstance

/-- Every Dedekind $\sigma$-complete lattice-ordered abelian group is sequentially collectively
order complete. -/
theorem isSeqCollOrderComplete_of_isDedekindSigmaComplete
    (E : Type*) [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Order.IsDedekindSigmaComplete E] :
    IsSeqCollOrderComplete E :=
  inferInstance

/-- Positive witness: `ℝ` is sequentially collectively order complete. -/
theorem isSeqCollOrderComplete_real : IsSeqCollOrderComplete ℝ :=
  inferInstance

/-- Positive witness: `ℕ → ℝ` is sequentially collectively order complete. -/
theorem isSeqCollOrderComplete_nat_real : IsSeqCollOrderComplete (ℕ → ℝ) :=
  inferInstance

/-- Negative witness: `ℚ` is not sequentially collectively order complete. -/
theorem not_isSeqCollOrderComplete_rat : ¬ IsSeqCollOrderComplete ℚ :=
  fun h ↦ not_isSeqOrderComplete_rat ((isSeqCollOrderComplete_iff_isSeqOrderComplete ℚ).mp h)

end Completeness

end Papers.arxiv_2408_03686
