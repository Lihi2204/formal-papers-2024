module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Dekimpe, Maarten Lathouwers, "The
   twisted conjugacy growth of virtually abelian groups", arXiv:2401.05046,
   https://arxiv.org/abs/2401.05046, DOI: https://doi.org/10.1016/j.jalgebra.2025.03.025.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FixedSubgroup.Lang
public import PaperLib.GroupTheory.GeometricGroupTheory.CayleyGraph
public import PaperLib.GroupTheory.Growth.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Twisted Conjugacy Growth and Asymptotic Comparison

Formalization of Section 1 (Subsections 1.1 and 1.2) of Dekimpe and Lathouwers,
*The twisted conjugacy growth of virtually abelian groups* (`arXiv:2401.05046`), in Lean with
standard axioms.

## Main declarations

- **Reidemeister invariants**: `reidemeisterNumber`, `reidemeisterSpectrum`.
- **Cayley graphs, word metrics, and word growth**: `cayleyGraph`, `wordDist`, `wordLen`,
  `closedBall`, `wordGrowthFn`.
- **Twisted conjugacy growth**: `twistedConjGrowthNat`, `twistedConjGrowthFn`,
  `HasTwistedConjGrowth`.
- **Asymptotic comparison**: `QuasiDom`, `QuasiEquiv`, `BigTheta`, `BigThetaNat`,
  `quasiEquiv_of_bigTheta`, `bigTheta_pow_of_quasiEquiv`,
  `zero_quasiEquiv_pow_zero_and_not_bigTheta`, `quasiEquiv_two_rpow_three_rpow`,
  `not_bigTheta_two_rpow_three_rpow`.
- **Independence of the finite generating set**: `vSet`, `vCard`,
  `vCard_quasiEquiv_of_generating`, `vCard_bigTheta_pow_of_generating`, `wordGrowthFn_quasiEquiv`,
  `twistedConjGrowthFn_quasiEquiv`, `hasTwistedConjGrowth_of_bigTheta`,
  `twistedConjGrowth_independent_of_generating`.

## Source correspondence

- `main.tex` (Section 1, lines 176–294):
  - Subsection 1.1 (lines 180–182): `reidemeisterNumber`, `reidemeisterSpectrum` (using
    `MonoidHom.IsTwistedConj`, `MonoidHom.TwistedConjClasses`, `MonoidHom.TwistedConjClasses.mk`).
  - `\label{def:word metric}`: `cayleyGraph`, `cayleyGraph_adj_iff`, `wordDist`,
    `dist_cayleyGraph_eq_wordDist`, `wordDist_eq_sInf_list`, `wordLen`, `wordLen_eq_wordDist`,
    `closedBall`, `mem_closedBall_nat_iff_exists_list`, `wordGrowthFn`.
  - `\label{def:twisted conjugacy growth}` and Remark: `twistedConjGrowthNat`,
    `twistedConjGrowthFn`, `HasTwistedConjGrowth`.
  - `\label{def:quasi-equivalent}`: `QuasiDom`, `QuasiEquiv`.
  - `\label{def:big Theta}`: `BigTheta`, `BigThetaNat`.
  - `\label{lem:asymptotics growth independent}`: `quasiEquiv_of_bigTheta`,
    `bigTheta_pow_of_quasiEquiv`, `zero_quasiEquiv_pow_zero_and_not_bigTheta`.
  - Remark after `\label{lem:asymptotics growth independent}`: `quasiEquiv_two_rpow_three_rpow`,
    `not_bigTheta_two_rpow_three_rpow`.
  - `\label{lem:V(r) independent of generating set}`: `vSet`, `vCard`,
    `vCard_quasiEquiv_of_generating`, `vCard_bigTheta_pow_of_generating`.
  - `\label{cor:B_G and f_R independent of generating set}`: `wordGrowthFn_quasiEquiv`,
    `twistedConjGrowthFn_quasiEquiv`.
  - `\label{cor:twisted conjugacy growth independent generating set}`:
    `hasTwistedConjGrowth_of_bigTheta`, `twistedConjGrowth_independent_of_generating`.

## Formalization Notes

- In Lemma 1.6, the converse statement claims
  without further restriction that for any non-decreasing function $f : \mathbb{R}_{\ge 0} \to
  \mathbb{R}_{\ge 0}$ and $k \in \mathbb{N}$, $f \sim (r \mapsto r^k)$ implies
  $f(r) = \Theta(r^k)$. When $k = 0$ and $f \equiv 0$, $f$ is non-decreasing and satisfies
  $f \sim (r \mapsto r^0)$ (with $b = c = 1$), yet $f(r) \neq \Theta(1)$ since $f(r) = 0$
  cannot satisfy $c_1 \cdot 1 \le f(r)$ for $c_1 > 0$; see
  `zero_quasiEquiv_pow_zero_and_not_bigTheta`. Including the sharp side condition
  `0 < k ∨ ∃ r₀ ≥ 0, 0 < f r₀` in `bigTheta_pow_of_quasiEquiv` restores equivalence (and is
  satisfied automatically in all group-growth applications where balls contain the identity).
-/

@[expose] public section

open Filter
open scoped Pointwise Topology

namespace Papers.arxiv_2401_05046

/-! ### Reidemeister Number and Reidemeister Spectrum -/

section Reidemeister

/-- The Reidemeister number $R(\varphi) \in \mathbb{N} \cup \{\infty\}$ of `φ : G →* G`. -/
noncomputable def reidemeisterNumber {G : Type*} [Group G] (φ : G →* G) : ℕ∞ :=
  ENat.card (MonoidHom.TwistedConjClasses φ)

/-- Definitional unfolding of `reidemeisterNumber`. -/
theorem reidemeisterNumber_def {G : Type*} [Group G] (φ : G →* G) :
    reidemeisterNumber φ = ENat.card (MonoidHom.TwistedConjClasses φ) := rfl

/-- Every group endomorphism has Reidemeister number at least `1`. -/
theorem one_le_reidemeisterNumber {G : Type*} [Group G] (φ : G →* G) :
    1 ≤ reidemeisterNumber φ :=
  (ENat.one_le_card_iff_nonempty (MonoidHom.TwistedConjClasses φ)).mpr inferInstance

/-- Every group endomorphism has strictly positive Reidemeister number. -/
theorem reidemeisterNumber_pos {G : Type*} [Group G] (φ : G →* G) :
    0 < reidemeisterNumber φ :=
  lt_of_lt_of_le zero_lt_one (one_le_reidemeisterNumber φ)

/-- The Reidemeister spectrum $\mathrm{Spec}_R(G) \subseteq \mathbb{N} \cup \{\infty\}$. -/
def reidemeisterSpectrum (G : Type*) [Group G] : Set ℕ∞ :=
  {R : ℕ∞ | ∃ φ : MulAut G, reidemeisterNumber (φ : G →* G) = R}

/-- Definitional unfolding of `reidemeisterSpectrum`. -/
theorem reidemeisterSpectrum_def (G : Type*) [Group G] :
    reidemeisterSpectrum G =
      {R : ℕ∞ | ∃ φ : MulAut G, reidemeisterNumber (φ : G →* G) = R} := rfl

/-- Membership characterization for `reidemeisterSpectrum`. -/
@[simp, grind =] theorem mem_reidemeisterSpectrum_iff {G : Type*} [Group G] {R : ℕ∞} :
    R ∈ reidemeisterSpectrum G ↔ ∃ φ : MulAut G, reidemeisterNumber (φ : G →* G) = R := Iff.rfl

end Reidemeister

/-! ### Cayley Graph, Word Metric, Word Length, Closed Balls, and Word Growth -/

section WordMetric

/-- The Cayley graph $\mathrm{Cay}(S, G)$ joining `u` to `u * s` for `s ∈ (S ∪ S⁻¹) \ {1}`. -/
def cayleyGraph (G : Type*) [Group G] (S : Finset G) : SimpleGraph G :=
  SimpleGraph.mulCayley ((S : Set G) ∪ (S : Set G)⁻¹)

variable {G : Type*} [Group G]

private lemma symm_union_inv (S : Finset G) :
    ((S : Set G) ∪ (S : Set G)⁻¹)⁻¹ = (S : Set G) ∪ (S : Set G)⁻¹ := by
  rw [Set.union_inv, inv_inv, Set.union_comm]

private lemma symmUnit_union_inv (S : Finset G) :
    Group.symmUnit ((S : Set G) ∪ (S : Set G)⁻¹) = Group.symmUnit (S : Set G) := by
  ext g; simp only [Group.mem_symmUnit_iff, Set.mem_union, Set.mem_inv, inv_inv]; tauto

/-- Definitional unfolding of `cayleyGraph`. -/
theorem cayleyGraph_def (S : Finset G) :
    cayleyGraph G S = SimpleGraph.mulCayley ((S : Set G) ∪ (S : Set G)⁻¹) := rfl

/-- Adjacency characterization in `cayleyGraph G S`. -/
@[simp, grind =] theorem cayleyGraph_adj_iff {S : Finset G} {u v : G} :
    (cayleyGraph G S).Adj u v ↔
      u ≠ v ∧ ∃ s ∈ ((S : Set G) ∪ (S : Set G)⁻¹) \ {1}, v = u * s := by
  rw [cayleyGraph_def, SimpleGraph.mulCayley_adj]
  refine and_congr_right fun hne ↦ ?_
  have hsymm : v⁻¹ * u ∈ (S : Set G) ∪ (S : Set G)⁻¹ ↔
      u⁻¹ * v ∈ (S : Set G) ∪ (S : Set G)⁻¹ := by
    nth_rw 1 [← symm_union_inv S]
    rw [Set.mem_inv, show (v⁻¹ * u)⁻¹ = u⁻¹ * v by simp [mul_inv_rev]]
  rw [hsymm, or_self]
  exact ⟨fun hu ↦ ⟨u⁻¹ * v, ⟨hu, fun h1 ↦ hne (inv_mul_eq_one.mp h1)⟩,
      (mul_inv_cancel_left u v).symm⟩,
    fun ⟨s, ⟨hs, _⟩, h⟩ ↦ by simpa [h, mul_assoc] using hs⟩

/-- The left-invariant word metric $d_S(g, h) = \|g^{-1} h\|_S \in \mathbb{N}$. -/
noncomputable def wordDist (S : Finset G) (g h : G) : ℕ := Group.wordLength (S : Set G) (g⁻¹ * h)

/-- Definitional unfolding of `wordDist`. -/
theorem wordDist_def (S : Finset G) (g h : G) :
    wordDist S g h = Group.wordLength (S : Set G) (g⁻¹ * h) := rfl

/-- Self-distance under `wordDist` is zero. -/
@[simp, grind =] theorem wordDist_self (S : Finset G) (g : G) : wordDist S g g = 0 := by
  simp [wordDist_def]

/-- Symmetry of `wordDist`. -/
theorem wordDist_comm (S : Finset G) (g h : G) : wordDist S g h = wordDist S h g := by
  rw [wordDist_def, wordDist_def, ← Group.wordLength_inv (S : Set G) (g⁻¹ * h)]
  simp [mul_inv_rev]

/-- Left-multiplication invariance of `wordDist`. -/
@[simp, grind =] theorem wordDist_mul_left (S : Finset G) (x g h : G) :
    wordDist S (x * g) (x * h) = wordDist S g h := by
  rw [wordDist_def, wordDist_def, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Triangle inequality for `wordDist` when `S` generates `G`. -/
theorem wordDist_triangle {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) (g h k : G) :
    wordDist S g k ≤ wordDist S g h + wordDist S h k := by
  rw [wordDist_def, wordDist_def, wordDist_def]
  exact (show g⁻¹ * k = (g⁻¹ * h) * (h⁻¹ * k) by simp [mul_assoc]) ▸
    Group.wordLength_mul_le hS (g⁻¹ * h) (h⁻¹ * k)

/-- Graph distance in `cayleyGraph G S` agrees with `wordDist S` when `S` generates `G`. -/
theorem dist_cayleyGraph_eq_wordDist {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    (g h : G) : (cayleyGraph G S).dist g h = wordDist S g h := by
  let U : Set G := (S : Set G) ∪ (S : Set G)⁻¹
  have hU : Group.IsSymmetricGeneratingSet U :=
    ⟨symm_union_inv S, eq_top_iff.mpr (hS ▸ Subgroup.closure_mono Set.subset_union_left)⟩
  have hlen : Group.wordLength U (g⁻¹ * h) = wordDist S g h := by
    rw [wordDist_def, Group.wordLength_def, Group.wordLength_def, symmUnit_union_inv]
  have hiso := (SimpleGraph.rightCayleyInvIso U).dist_eq g⁻¹ h⁻¹
  simp only [SimpleGraph.rightCayleyInvIso_apply, inv_inv] at hiso
  rw [cayleyGraph_def, show ((S : Set G) ∪ (S : Set G)⁻¹) = U from rfl, hiso,
    SimpleGraph.dist_rightCayley_eq_wordLength hU, inv_inv, ← hlen,
    ← Group.wordLength_inv U (h⁻¹ * g), mul_inv_rev, inv_inv]

/-- List-infimum formula for `wordDist S g h`. -/
theorem wordDist_eq_sInf_list (S : Finset G) (g h : G) :
    wordDist S g h = sInf {k : ℕ | ∃ l : List G,
      (∀ s ∈ l, s ∈ (S : Set G) ∪ (S : Set G)⁻¹) ∧ l.length = k ∧ g⁻¹ * h = l.prod} := by
  let U : Set G := (S : Set G) ∪ (S : Set G)⁻¹
  have hlen : wordDist S g h = Monoid.setWordLength U (g⁻¹ * h) := by
    rw [wordDist_def, Group.wordLength_def, ← symmUnit_union_inv S, ← Group.wordLength_def,
      Group.wordLength_eq_setWordLength_of_symm (symm_union_inv S)]
  rw [hlen, Monoid.setWordLength_def]; congr 1; ext k
  exact ⟨fun ⟨l, ⟨hlU, hprod⟩, hk⟩ ↦ ⟨l, hlU, hk, hprod.symm⟩,
    fun ⟨l, hlU, hk, hprod⟩ ↦ ⟨l, ⟨hlU, hprod.symm⟩, hk⟩⟩

/-- The word length $\|g\|_S \in \mathbb{N}$ of `g : G` with respect to `S : Finset G`. -/
noncomputable def wordLen (S : Finset G) (g : G) : ℕ := Group.wordLength (S : Set G) g

/-- Definitional unfolding of `wordLen`. -/
theorem wordLen_def (S : Finset G) (g : G) : wordLen S g = Group.wordLength (S : Set G) g := rfl

/-- Word length coincides with `wordDist S g 1`. -/
theorem wordLen_eq_wordDist (S : Finset G) (g : G) : wordLen S g = wordDist S g 1 := by
  rw [wordLen_def, wordDist_def, mul_one, Group.wordLength_inv]

/-- Word length coincides with `wordDist S 1 g`. -/
theorem wordDist_one_left (S : Finset G) (g : G) : wordDist S 1 g = wordLen S g := by
  rw [wordDist_def, inv_one, one_mul, wordLen_def]

/-- The identity element has word length `0`. -/
@[simp, grind =] theorem wordLen_one (S : Finset G) : wordLen S (1 : G) = 0 :=
  Group.wordLength_one (S : Set G)

/-- Inversion preserves word length. -/
@[simp, grind =] theorem wordLen_inv (S : Finset G) (g : G) : wordLen S g⁻¹ = wordLen S g :=
  Group.wordLength_inv (S : Set G) g

/-- Subadditivity of `wordLen` when `S` generates `G`. -/
theorem wordLen_mul_le {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) (g h : G) :
    wordLen S (g * h) ≤ wordLen S g + wordLen S h := Group.wordLength_mul_le hS g h

/-- Closed ball $B_G^S(r) = B_G^S(\lfloor r \rfloor)$ of radius `r : ℝ` around `1`. -/
noncomputable def closedBall [DecidableEq G] (S : Finset G) (r : ℝ) : Finset G :=
  Group.wordBall S ⌊r⌋₊

/-- Definitional unfolding of `closedBall`. -/
theorem closedBall_def [DecidableEq G] (S : Finset G) (r : ℝ) :
    closedBall S r = Group.wordBall S ⌊r⌋₊ := rfl

/-- Membership characterization for `closedBall S r`. -/
@[simp, grind =] theorem mem_closedBall_iff [DecidableEq G] {S : Finset G} {r : ℝ} {g : G} :
    g ∈ closedBall S r ↔ g ∈ Subgroup.closure (S : Set G) ∧ wordLen S g ≤ ⌊r⌋₊ :=
  Group.mem_wordBall_iff

/-- Membership in `closedBall S r` for generating `S` and `r ≥ 0`. -/
theorem mem_closedBall_iff_of_nonneg [DecidableEq G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) {r : ℝ} (hr : 0 ≤ r) {g : G} :
    g ∈ closedBall S r ↔ (wordLen S g : ℝ) ≤ r := by
  rw [mem_closedBall_iff, hS, and_iff_right (Subgroup.mem_top g), Nat.le_floor_iff hr]

/-- Word-product characterization of `closedBall S (n : ℝ)` for natural radii `n : ℕ`. -/
theorem mem_closedBall_nat_iff_exists_list [DecidableEq G] {S : Finset G} {n : ℕ} {g : G} :
    g ∈ closedBall S (n : ℝ) ↔
      ∃ l : List G, (∀ s ∈ l, s ∈ (S : Set G) ∪ (S : Set G)⁻¹) ∧ l.length ≤ n ∧ g = l.prod := by
  let U : Set G := (S : Set G) ∪ (S : Set G)⁻¹
  have hcl : (Submonoid.closure U : Set G) = (Subgroup.closure (S : Set G) : Set G) := by
    rw [← Subgroup.coe_toSubmonoid, Subgroup.closure_toSubmonoid]
  have hlen : wordLen S g = Monoid.setWordLength U g := by
    rw [wordLen_def, Group.wordLength_def, ← symmUnit_union_inv S, ← Group.wordLength_def,
      Group.wordLength_eq_setWordLength_of_symm (symm_union_inv S)]
  rw [mem_closedBall_iff, Nat.floor_natCast, hlen]
  refine ⟨fun ⟨hg, hle⟩ ↦ ?_, fun ⟨l, hlU, hle, hg⟩ ↦ ?_⟩
  · have hgU : g ∈ Submonoid.closure U := by rwa [← SetLike.mem_coe, hcl]
    obtain ⟨l, hl, hl_len⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hgU
    exact ⟨l, hl.1, hl_len.symm ▸ hle, hl.2.symm⟩
  · have hl : Monoid.IsWordOver U l g := ⟨hlU, hg.symm⟩
    refine ⟨?_, (Monoid.setWordLength_le_length hl).trans hle⟩
    have hl_mem : g ∈ Submonoid.closure U := hl.mem_closure
    rwa [← SetLike.mem_coe, hcl] at hl_mem

/-- Monotonicity of `closedBall S` in `r`. -/
theorem closedBall_mono [DecidableEq G] (S : Finset G) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    closedBall S r₁ ⊆ closedBall S r₂ := Group.wordBall_mono (Nat.floor_mono h)

/-- The identity `1` belongs to every closed ball `closedBall S r`. -/
theorem one_mem_closedBall [DecidableEq G] (S : Finset G) (r : ℝ) : (1 : G) ∈ closedBall S r :=
  Group.one_mem_wordBall S ⌊r⌋₊

/-- Closed balls depend only on `⌊r⌋₊`. -/
theorem closedBall_floor [DecidableEq G] (S : Finset G) (r : ℝ) :
    closedBall S (⌊r⌋₊ : ℝ) = closedBall S r := by
  rw [closedBall_def, closedBall_def, Nat.floor_natCast]

/-- The real-extended word growth function $\beta_G^S(r) = \beta_G^S(\lfloor r \rfloor)$. -/
noncomputable def wordGrowthFn (S : Finset G) (r : ℝ) : ℝ := (Group.wordGrowth S ⌊r⌋₊ : ℝ)

/-- Definitional unfolding of `wordGrowthFn`. -/
theorem wordGrowthFn_def (S : Finset G) (r : ℝ) :
    wordGrowthFn S r = (Group.wordGrowth S ⌊r⌋₊ : ℝ) := rfl

/-- `wordGrowthFn S r` equals `(closedBall S r).card`. -/
theorem wordGrowthFn_eq_card_closedBall [DecidableEq G] (S : Finset G) (r : ℝ) :
    wordGrowthFn S r = ((closedBall S r).card : ℝ) := by
  rw [wordGrowthFn_def, closedBall_def, Group.card_wordBall]

/-- Nonnegativity of `wordGrowthFn`. -/
theorem wordGrowthFn_nonneg (S : Finset G) (r : ℝ) : 0 ≤ wordGrowthFn S r := Nat.cast_nonneg _

/-- Global monotonicity of `wordGrowthFn S` on `ℝ`. -/
theorem monotone_wordGrowthFn (S : Finset G) : Monotone (wordGrowthFn S) := fun _ _ h ↦ by
  rw [wordGrowthFn_def, wordGrowthFn_def]
  exact Nat.cast_le.mpr (Group.wordGrowth_mono (Nat.floor_mono h))

/-- Monotonicity of `wordGrowthFn S` on `[0, ∞)`. -/
theorem monotoneOn_wordGrowthFn (S : Finset G) : MonotoneOn (wordGrowthFn S) (Set.Ici 0) :=
  (monotone_wordGrowthFn S).monotoneOn _

/-- Every ball contains `1`, so `1 ≤ wordGrowthFn S r`. -/
theorem one_le_wordGrowthFn (S : Finset G) (r : ℝ) : 1 ≤ wordGrowthFn S r := by
  rw [wordGrowthFn_def]; exact_mod_cast Group.one_le_wordGrowth S ⌊r⌋₊

/-- Word growth depends only on `⌊r⌋₊`. -/
theorem wordGrowthFn_floor (S : Finset G) (r : ℝ) :
    wordGrowthFn S (⌊r⌋₊ : ℝ) = wordGrowthFn S r := by
  rw [wordGrowthFn_def, wordGrowthFn_def, Nat.floor_natCast]

end WordMetric

/-! ### Twisted Conjugacy Growth -/

section TwistedConjGrowth

variable {G : Type*} [Group G]

private lemma finite_symmUnit_pow (S : Finset G) :
    ∀ n : ℕ, (Group.symmUnit (S : Set G) ^ n).Finite := by
  classical
  intro n; rw [← Group.coe_wordBall]; exact Finset.finite_toSet _

/-- Natural-number twisted conjugacy growth $f_R^S(n) = \#\{[g]_\varphi \mid g \in B_G^S(n)\}$. -/
noncomputable def twistedConjGrowthNat (φ : G →* G) (S : Finset G) (n : ℕ) : ℕ :=
  (MonoidHom.TwistedConjClasses.mk φ '' (Group.symmUnit (S : Set G) ^ n)).ncard

/-- Definitional unfolding of `twistedConjGrowthNat`. -/
theorem twistedConjGrowthNat_def (φ : G →* G) (S : Finset G) (n : ℕ) :
    twistedConjGrowthNat φ S n =
      (MonoidHom.TwistedConjClasses.mk φ '' (Group.symmUnit (S : Set G) ^ n)).ncard := rfl

/-- Finset-image cardinality formula for `twistedConjGrowthNat`. -/
theorem twistedConjGrowthNat_eq_card [DecidableEq G] (φ : G →* G)
    [DecidableEq (MonoidHom.TwistedConjClasses φ)] (S : Finset G) (n : ℕ) :
    twistedConjGrowthNat φ S n =
      ((Group.wordBall S n).image (MonoidHom.TwistedConjClasses.mk φ)).card := by
  rw [twistedConjGrowthNat_def, ← Group.coe_wordBall, ← Finset.coe_image, Set.ncard_coe_finset]

/-- Lower bound `1 ≤ twistedConjGrowthNat φ S n`. -/
theorem one_le_twistedConjGrowthNat (φ : G →* G) (S : Finset G) (n : ℕ) :
    1 ≤ twistedConjGrowthNat φ S n := by
  classical
  rw [twistedConjGrowthNat_eq_card]
  exact Finset.card_pos.mpr ⟨1, Finset.mem_image.mpr ⟨1, Group.one_mem_wordBall S n, rfl⟩⟩

/-- Twisted conjugacy growth never exceeds word growth: `f_R^S(n) ≤ β_G^S(n)`. -/
theorem twistedConjGrowthNat_le_wordGrowth (φ : G →* G) (S : Finset G) (n : ℕ) :
    twistedConjGrowthNat φ S n ≤ Group.wordGrowth S n := by
  classical
  rw [twistedConjGrowthNat_eq_card, ← Group.card_wordBall]; exact Finset.card_image_le

/-- Monotonicity of `twistedConjGrowthNat φ S` on `ℕ`. -/
theorem twistedConjGrowthNat_mono (φ : G →* G) (S : Finset G) {m n : ℕ} (h : m ≤ n) :
    twistedConjGrowthNat φ S m ≤ twistedConjGrowthNat φ S n := by
  classical
  rw [twistedConjGrowthNat_eq_card, twistedConjGrowthNat_eq_card]
  exact Finset.card_le_card (Finset.image_subset_image (Group.wordBall_mono h))

/-- Real-extended twisted conjugacy growth $f_R^S(r) = f_R^S(\lfloor r \rfloor)$. -/
noncomputable def twistedConjGrowthFn (φ : G →* G) (S : Finset G) (r : ℝ) : ℝ :=
  (twistedConjGrowthNat φ S ⌊r⌋₊ : ℝ)

/-- Definitional unfolding of `twistedConjGrowthFn`. -/
theorem twistedConjGrowthFn_def (φ : G →* G) (S : Finset G) (r : ℝ) :
    twistedConjGrowthFn φ S r = (twistedConjGrowthNat φ S ⌊r⌋₊ : ℝ) := rfl

/-- Finset-image cardinality formula for `twistedConjGrowthFn`. -/
theorem twistedConjGrowthFn_eq_card_closedBall [DecidableEq G] (φ : G →* G)
    [DecidableEq (MonoidHom.TwistedConjClasses φ)] (S : Finset G) (r : ℝ) :
    twistedConjGrowthFn φ S r =
      (((closedBall S r).image (MonoidHom.TwistedConjClasses.mk φ)).card : ℝ) := by
  rw [twistedConjGrowthFn_def, closedBall_def, twistedConjGrowthNat_eq_card]

/-- Nonnegativity of `twistedConjGrowthFn`. -/
theorem twistedConjGrowthFn_nonneg (φ : G →* G) (S : Finset G) (r : ℝ) :
    0 ≤ twistedConjGrowthFn φ S r := Nat.cast_nonneg _

/-- Global monotonicity of `twistedConjGrowthFn φ S` on `ℝ`. -/
theorem monotone_twistedConjGrowthFn (φ : G →* G) (S : Finset G) :
    Monotone (twistedConjGrowthFn φ S) := fun _ _ h ↦ by
  rw [twistedConjGrowthFn_def, twistedConjGrowthFn_def]
  exact Nat.cast_le.mpr (twistedConjGrowthNat_mono φ S (Nat.floor_mono h))

/-- Monotonicity of `twistedConjGrowthFn φ S` on `[0, ∞)`. -/
theorem monotoneOn_twistedConjGrowthFn (φ : G →* G) (S : Finset G) :
    MonotoneOn (twistedConjGrowthFn φ S) (Set.Ici 0) :=
  (monotone_twistedConjGrowthFn φ S).monotoneOn _

/-- Lower bound `1 ≤ twistedConjGrowthFn φ S r`. -/
theorem one_le_twistedConjGrowthFn (φ : G →* G) (S : Finset G) (r : ℝ) :
    1 ≤ twistedConjGrowthFn φ S r := by
  rw [twistedConjGrowthFn_def]; exact_mod_cast one_le_twistedConjGrowthNat φ S ⌊r⌋₊

/-- Upper bound `twistedConjGrowthFn φ S r ≤ wordGrowthFn S r`. -/
theorem twistedConjGrowthFn_le_wordGrowthFn (φ : G →* G) (S : Finset G) (r : ℝ) :
    twistedConjGrowthFn φ S r ≤ wordGrowthFn S r := by
  rw [twistedConjGrowthFn_def, wordGrowthFn_def]
  exact_mod_cast twistedConjGrowthNat_le_wordGrowth φ S ⌊r⌋₊

/-- Twisted conjugacy growth depends only on `⌊r⌋₊`. -/
theorem twistedConjGrowthFn_floor (φ : G →* G) (S : Finset G) (r : ℝ) :
    twistedConjGrowthFn φ S (⌊r⌋₊ : ℝ) = twistedConjGrowthFn φ S r := by
  rw [twistedConjGrowthFn_def, twistedConjGrowthFn_def, Nat.floor_natCast]

/-- `HasTwistedConjGrowth φ S α` holds when
$\lim_{r \to \infty} \frac{\log f_R^S(r)}{\log \beta_G^S(r)} = \alpha$. -/
def HasTwistedConjGrowth (φ : G →* G) (S : Finset G) (α : ℝ) : Prop :=
  Tendsto (fun r : ℝ ↦ Real.log (twistedConjGrowthFn φ S r) / Real.log (wordGrowthFn S r))
    atTop (𝓝 α)

/-- Definitional unfolding of `HasTwistedConjGrowth`. -/
theorem hasTwistedConjGrowth_def (φ : G →* G) (S : Finset G) (α : ℝ) :
    HasTwistedConjGrowth φ S α =
      Tendsto (fun r : ℝ ↦ Real.log (twistedConjGrowthFn φ S r) / Real.log (wordGrowthFn S r))
        atTop (𝓝 α) := rfl

/-- Logical characterization of `HasTwistedConjGrowth`. -/
@[simp, grind =] theorem hasTwistedConjGrowth_iff {φ : G →* G} {S : Finset G} {α : ℝ} :
    HasTwistedConjGrowth φ S α ↔
      Tendsto (fun r : ℝ ↦ Real.log (twistedConjGrowthFn φ S r) / Real.log (wordGrowthFn S r))
        atTop (𝓝 α) := Iff.rfl

end TwistedConjGrowth

/-! ### Asymptotic Growth Comparison: Quasi-Equivalence and Big-Theta -/

section Asymptotics

/-- Quasi-dominance `f ≺ g` on `[0, ∞)`: there exist `b, c > 0` with
`f r ≤ c * g (c * r + b) + b` for all `r ≥ 0`. -/
def QuasiDom (f g : ℝ → ℝ) : Prop :=
  ∃ b > 0, ∃ c > 0, ∀ r ≥ 0, f r ≤ c * g (c * r + b) + b

/-- Definitional unfolding of `QuasiDom`. -/
theorem quasiDom_def (f g : ℝ → ℝ) :
    QuasiDom f g = (∃ b > 0, ∃ c > 0, ∀ r ≥ 0, f r ≤ c * g (c * r + b) + b) := rfl

/-- Logical characterization of `QuasiDom`. -/
@[simp, grind =] theorem quasiDom_iff {f g : ℝ → ℝ} :
    QuasiDom f g ↔ ∃ b > 0, ∃ c > 0, ∀ r ≥ 0, f r ≤ c * g (c * r + b) + b := Iff.rfl

/-- Pointwise dominance on `[0, ∞)` implies `QuasiDom` into a non-decreasing function. -/
theorem QuasiDom.of_le {f g : ℝ → ℝ} (hle : ∀ r ≥ 0, f r ≤ g r)
    (hg : MonotoneOn g (Set.Ici 0)) : QuasiDom f g := by
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun r hr ↦ ?_⟩
  have h1 : g r ≤ g (1 * r + 1) := hg hr (Set.mem_Ici.mpr (by linarith)) (by linarith)
  calc f r ≤ g r := hle r hr
    _ ≤ g (1 * r + 1) := h1
    _ ≤ 1 * g (1 * r + 1) + 1 := by rw [one_mul]; linarith

/-- Eventual dominance on `[0, ∞)` implies `QuasiDom` for non-decreasing `f`. -/
theorem QuasiDom.of_eventually_le {f g : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ici 0))
    (hev : ∃ r₀ ≥ 0, ∀ r ≥ r₀, f r ≤ g r) : QuasiDom f g := by
  obtain ⟨r₀, _, hle⟩ := hev
  let b : ℝ := max r₀ 1
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right r₀ 1)
  refine ⟨b, hb, 1, zero_lt_one, fun r hr ↦ ?_⟩
  have hr_ge : r₀ ≤ 1 * r + b := by have : r₀ ≤ b := le_max_left r₀ 1; linarith
  calc f r ≤ f (1 * r + b) := hf_mono hr (Set.mem_Ici.mpr (by linarith)) (by linarith)
    _ ≤ g (1 * r + b) := hle (1 * r + b) hr_ge
    _ ≤ 1 * g (1 * r + b) + b := by rw [one_mul]; linarith

/-- Reflexivity of `QuasiDom` on functions non-decreasing on `[0, ∞)`. -/
theorem QuasiDom.refl {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0)) : QuasiDom f f :=
  QuasiDom.of_le (fun _ _ ↦ le_rfl) hf

/-- Transitivity of `QuasiDom` when the target function `h` is non-decreasing on `[0, ∞)`. -/
theorem QuasiDom.trans {f g h : ℝ → ℝ} (hfg : QuasiDom f g) (hgh : QuasiDom g h)
    (hh : MonotoneOn h (Set.Ici 0)) : QuasiDom f h := by
  obtain ⟨b₁, hb₁, c₁, hc₁, h₁⟩ := hfg
  obtain ⟨b₂, hb₂, c₂, hc₂, h₂⟩ := hgh
  let b : ℝ := max (c₂ * b₁ + b₂) (c₁ * b₂ + b₁)
  have hb : 0 < b := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨b, hb, c₁ * c₂, mul_pos hc₁ hc₂, fun r hr ↦ ?_⟩
  have hh_mono : h (c₂ * (c₁ * r + b₁) + b₂) ≤ h (c₁ * c₂ * r + b) :=
    hh (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (add_nonneg (by positivity) hb.le))
      (by have : c₂ * b₁ + b₂ ≤ b := le_max_left _ _; linarith)
  have hconst_le : c₁ * b₂ + b₁ ≤ b := le_max_right _ _
  calc f r ≤ c₁ * g (c₁ * r + b₁) + b₁ := h₁ r hr
    _ ≤ c₁ * (c₂ * h (c₂ * (c₁ * r + b₁) + b₂) + b₂) + b₁ := by
      gcongr; exact h₂ (c₁ * r + b₁) (by positivity)
    _ = c₁ * c₂ * h (c₂ * (c₁ * r + b₁) + b₂) + (c₁ * b₂ + b₁) := by ring
    _ ≤ c₁ * c₂ * h (c₁ * c₂ * r + b) + b := by gcongr

/-- Eventual scalar dominance on `[0, ∞)` implies `QuasiDom` for non-decreasing functions. -/
theorem QuasiDom.of_eventually_le_nonneg_monotone {f g : ℝ → ℝ}
    (hg : ∀ r ≥ 0, 0 ≤ g r) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hg_mono : MonotoneOn g (Set.Ici 0))
    (hev : ∃ c > 0, ∃ r₀ ≥ 0, ∀ r ≥ r₀, f r ≤ c * g r) : QuasiDom f g := by
  obtain ⟨c₀, _, r₀, hr₀, hle⟩ := hev
  let b : ℝ := max r₀ 1
  let c : ℝ := max c₀ 1
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right r₀ 1)
  have hc1 : 1 ≤ c := le_max_right c₀ 1
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  refine ⟨b, hb, c, hc, fun r hr ↦ ?_⟩
  have hrb_nn : 0 ≤ r + b := add_nonneg hr hb.le
  have hcrb_nn : 0 ≤ c * r + b := add_nonneg (mul_nonneg hc.le hr) hb.le
  have hcrb : r + b ≤ c * r + b := by have := le_mul_of_one_le_left hr hc1; linarith
  have hr_ge : r₀ ≤ r + b := by have : r₀ ≤ b := le_max_left r₀ 1; linarith
  calc f r ≤ f (r + b) := hf_mono hr (Set.mem_Ici.mpr hrb_nn) (by linarith)
    _ ≤ c₀ * g (r + b) := hle (r + b) hr_ge
    _ ≤ c * g (r + b) := mul_le_mul_of_nonneg_right (le_max_left c₀ 1) (hg _ hrb_nn)
    _ ≤ c * g (c * r + b) :=
      mul_le_mul_of_nonneg_left (hg_mono (Set.mem_Ici.mpr hrb_nn) (Set.mem_Ici.mpr hcrb_nn) hcrb)
        hc.le
    _ ≤ c * g (c * r + b) + b := le_add_of_nonneg_right hb.le

/-- Quasi-equivalence `f ~ g` on `[0, ∞)`: `QuasiDom f g ∧ QuasiDom g f`. -/
def QuasiEquiv (f g : ℝ → ℝ) : Prop := QuasiDom f g ∧ QuasiDom g f

/-- Definitional unfolding of `QuasiEquiv`. -/
theorem quasiEquiv_def (f g : ℝ → ℝ) : QuasiEquiv f g = (QuasiDom f g ∧ QuasiDom g f) := rfl

/-- Logical characterization of `QuasiEquiv`. -/
@[simp, grind =] theorem quasiEquiv_iff {f g : ℝ → ℝ} :
    QuasiEquiv f g ↔ QuasiDom f g ∧ QuasiDom g f := Iff.rfl

/-- Reflexivity of `QuasiEquiv` on functions non-decreasing on `[0, ∞)`. -/
theorem QuasiEquiv.refl {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0)) : QuasiEquiv f f :=
  ⟨QuasiDom.refl hf, QuasiDom.refl hf⟩

/-- Symmetry of `QuasiEquiv`. -/
theorem QuasiEquiv.symm {f g : ℝ → ℝ} (h : QuasiEquiv f g) : QuasiEquiv g f := ⟨h.2, h.1⟩

/-- Transitivity of `QuasiEquiv` when the endpoints are non-decreasing on `[0, ∞)`. -/
theorem QuasiEquiv.trans {f g h : ℝ → ℝ} (hfg : QuasiEquiv f g) (hgh : QuasiEquiv g h)
    (hf : MonotoneOn f (Set.Ici 0)) (hh : MonotoneOn h (Set.Ici 0)) : QuasiEquiv f h :=
  ⟨hfg.1.trans hgh.1 hh, hgh.2.trans hfg.2 hf⟩

/-- Asymptotic $\Theta$-equivalence `f(r) = Θ(g(r))` as `r → ∞`. -/
def BigTheta (f g : ℝ → ℝ) : Prop :=
  ∃ c₁ > 0, ∃ c₂ > 0, ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ r : ℝ, (n₀ : ℝ) ≤ r → c₁ * g r ≤ f r ∧ f r ≤ c₂ * g r

/-- Definitional unfolding of `BigTheta`. -/
theorem bigTheta_def (f g : ℝ → ℝ) :
    BigTheta f g = (∃ c₁ > 0, ∃ c₂ > 0, ∃ n₀ : ℕ, 0 < n₀ ∧
      ∀ r : ℝ, (n₀ : ℝ) ≤ r → c₁ * g r ≤ f r ∧ f r ≤ c₂ * g r) := rfl

/-- Logical characterization of `BigTheta`. -/
@[simp, grind =] theorem bigTheta_iff {f g : ℝ → ℝ} :
    BigTheta f g ↔ ∃ c₁ > 0, ∃ c₂ > 0, ∃ n₀ : ℕ, 0 < n₀ ∧
      ∀ r : ℝ, (n₀ : ℝ) ≤ r → c₁ * g r ≤ f r ∧ f r ≤ c₂ * g r := Iff.rfl

/-- Reflexivity of `BigTheta`. -/
theorem BigTheta.refl (f : ℝ → ℝ) : BigTheta f f :=
  ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, fun _ _ ↦ by simp⟩

/-- Symmetry of `BigTheta`. -/
theorem BigTheta.symm {f g : ℝ → ℝ} (h : BigTheta f g) : BigTheta g f := by
  obtain ⟨c₁, hc₁, c₂, hc₂, n₀, hn₀, hbd⟩ := h
  refine ⟨c₂⁻¹, inv_pos.mpr hc₂, c₁⁻¹, inv_pos.mpr hc₁, n₀, hn₀, fun r hr ↦ ?_⟩
  exact ⟨(inv_mul_cancel_left₀ hc₂.ne' (g r) ▸
      mul_le_mul_of_nonneg_left (hbd r hr).2 (inv_nonneg.mpr hc₂.le)),
    ((inv_mul_cancel_left₀ hc₁.ne' (g r)).symm ▸
      mul_le_mul_of_nonneg_left (hbd r hr).1 (inv_nonneg.mpr hc₁.le))⟩

/-- Transitivity of `BigTheta`. -/
theorem BigTheta.trans {f g h : ℝ → ℝ} (hfg : BigTheta f g) (hgh : BigTheta g h) :
    BigTheta f h := by
  obtain ⟨c₁, hc₁, c₂, hc₂, n₁, hn₁, h₁⟩ := hfg
  obtain ⟨d₁, hd₁, d₂, hd₂, n₂, hn₂, h₂⟩ := hgh
  refine ⟨c₁ * d₁, mul_pos hc₁ hd₁, c₂ * d₂, mul_pos hc₂ hd₂, max n₁ n₂,
    lt_of_lt_of_le hn₁ (le_max_left n₁ n₂), fun r hr ↦ ?_⟩
  obtain ⟨h1lo, h1hi⟩ := h₁ r (le_trans (Nat.cast_le.mpr (le_max_left n₁ n₂)) hr)
  obtain ⟨h2lo, h2hi⟩ := h₂ r (le_trans (Nat.cast_le.mpr (le_max_right n₁ n₂)) hr)
  exact ⟨by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left h2lo hc₁.le).trans h1lo,
    by rw [mul_assoc]; exact h1hi.trans (mul_le_mul_of_nonneg_left h2hi hc₂.le)⟩

/-- `BigTheta` is invariant under eventual equality in the first argument. -/
theorem BigTheta.congr_left {f₁ f₂ g : ℝ → ℝ}
    (h : ∃ n₁ : ℕ, ∀ r : ℝ, (n₁ : ℝ) ≤ r → f₁ r = f₂ r) : BigTheta f₁ g ↔ BigTheta f₂ g := by
  obtain ⟨n₁, heq⟩ := h
  suffices ∀ {u v : ℝ → ℝ}, (∀ r : ℝ, (n₁ : ℝ) ≤ r → u r = v r) → BigTheta u g → BigTheta v g from
    ⟨this heq, this fun r hr ↦ (heq r hr).symm⟩
  intro u v huv ⟨c₁, hc₁, c₂, hc₂, n₀, hn₀, hbd⟩
  refine ⟨c₁, hc₁, c₂, hc₂, max n₀ n₁, lt_of_lt_of_le hn₀ (le_max_left n₀ n₁), fun r hr ↦ ?_⟩
  simpa only [huv r (le_trans (Nat.cast_le.mpr (le_max_right n₀ n₁)) hr)] using
    hbd r (le_trans (Nat.cast_le.mpr (le_max_left n₀ n₁)) hr)

/-- `BigTheta` is invariant under eventual equality in the second argument. -/
theorem BigTheta.congr_right {f g₁ g₂ : ℝ → ℝ}
    (h : ∃ n₁ : ℕ, ∀ r : ℝ, (n₁ : ℝ) ≤ r → g₁ r = g₂ r) : BigTheta f g₁ ↔ BigTheta f g₂ :=
  ⟨fun hfg ↦ (BigTheta.congr_left (g := f) h).mp hfg.symm |>.symm,
   fun hfg ↦ (BigTheta.congr_left (g := f) h).mpr hfg.symm |>.symm⟩

/-- Positive scalar multiplication preserves `BigTheta`. -/
theorem BigTheta.const_mul {c : ℝ} (hc : 0 < c) {f g : ℝ → ℝ} :
    BigTheta (fun r ↦ c * f r) g ↔ BigTheta f g := by
  refine ⟨fun ⟨c₁, hc₁, c₂, hc₂, n₀, hn₀, hbd⟩ ↦
      ⟨c⁻¹ * c₁, mul_pos (inv_pos.mpr hc) hc₁, c⁻¹ * c₂, mul_pos (inv_pos.mpr hc) hc₂, n₀, hn₀,
        fun r hr ↦ ⟨(inv_mul_cancel_left₀ hc.ne' (f r) ▸ by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hbd r hr).1 (inv_nonneg.mpr hc.le)),
          ((inv_mul_cancel_left₀ hc.ne' (f r)).symm ▸ by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hbd r hr).2 (inv_nonneg.mpr hc.le))⟩⟩,
    fun ⟨c₁, hc₁, c₂, hc₂, n₀, hn₀, hbd⟩ ↦
      ⟨c * c₁, mul_pos hc hc₁, c * c₂, mul_pos hc hc₂, n₀, hn₀, fun r hr ↦
        ⟨by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hbd r hr).1 hc.le,
         by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hbd r hr).2 hc.le⟩⟩⟩

/-- Two polynomial power functions `r ↦ r ^ k` and `r ↦ r ^ l` are `BigTheta`-equivalent iff
`k = l`. -/
theorem BigTheta.pow_eq_iff {k l : ℕ} :
    BigTheta (fun r : ℝ ↦ r ^ k) (fun r : ℝ ↦ r ^ l) ↔ k = l := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ BigTheta.refl _⟩
  obtain ⟨c₁, hc₁, c₂, _, n₀, hn₀, hbd⟩ := h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hkl | hlk
  · let M : ℕ := max n₀ (⌈c₁⁻¹⌉₊ + 1)
    have hM1 : c₁⁻¹ < (M : ℝ) := lt_of_le_of_lt (Nat.le_ceil c₁⁻¹)
      (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right n₀ _))
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast lt_of_lt_of_le hn₀ (le_max_left n₀ _)
    have hpow : (M : ℝ) ^ k * (M : ℝ) ≤ (M : ℝ) ^ l :=
      (pow_succ (M : ℝ) k).symm ▸ pow_le_pow_right₀ hM_ge1 hkl
    have hlo := (hbd (M : ℝ) (Nat.cast_le.mpr (le_max_left n₀ _))).1
    have hmul : (M : ℝ) ^ k * (c₁ * (M : ℝ)) ≤ (M : ℝ) ^ k * 1 := by
      have := mul_le_mul_of_nonneg_left hpow hc₁.le; dsimp only at hlo; linarith
    have := le_of_mul_le_mul_left hmul (pow_pos (by linarith) k)
    have : 1 < c₁ * (M : ℝ) := (inv_lt_iff_one_lt_mul₀' hc₁).mp hM1
    linarith
  · let M : ℕ := max n₀ (⌈c₂⌉₊ + 1)
    have hM2 : c₂ < (M : ℝ) := lt_of_le_of_lt (Nat.le_ceil c₂)
      (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right n₀ _))
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast lt_of_lt_of_le hn₀ (le_max_left n₀ _)
    have hpow : (M : ℝ) ^ l * (M : ℝ) ≤ (M : ℝ) ^ k :=
      (pow_succ (M : ℝ) l).symm ▸ pow_le_pow_right₀ hM_ge1 hlk
    have hhi := (hbd (M : ℝ) (Nat.cast_le.mpr (le_max_left n₀ _))).2
    have hmul : (M : ℝ) ^ l * (M : ℝ) ≤ (M : ℝ) ^ l * c₂ := by dsimp only at hhi; linarith
    have := le_of_mul_le_mul_left hmul (pow_pos (by linarith) l)
    linarith

/-- Nonempty finite sums of functions of polynomial `BigTheta`-growth grow as `r ^ max d_i`. -/
theorem BigTheta.sum_finset_pow {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ → ℝ} {d : ι → ℕ} (hf : ∀ i ∈ s, BigTheta (f i) (fun r ↦ r ^ d i)) :
    BigTheta (fun r ↦ ∑ i ∈ s, f i r) (fun r ↦ r ^ (s.sup' hs d)) := by
  classical
  choose c₁ hc₁ c₂ hc₂ n₀ hn₀ hbd using fun (i : {i : ι // i ∈ s}) ↦ hf i.1 i.2
  obtain ⟨i_max, hi_max, hd_max⟩ := Finset.exists_mem_eq_sup' hs d
  let N : ℕ := max 1 (s.attach.sup n₀)
  let C₂ : ℝ := ∑ i ∈ s.attach, c₂ i
  have hC₂_pos : 0 < C₂ :=
    Finset.sum_pos (fun i _ ↦ hc₂ i) ⟨⟨i_max, hi_max⟩, Finset.mem_attach _ _⟩
  refine ⟨c₁ ⟨i_max, hi_max⟩, hc₁ ⟨i_max, hi_max⟩, C₂, hC₂_pos, N,
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _), fun r hr ↦ ?_⟩
  have hr1 : (1 : ℝ) ≤ r := le_trans (by exact_mod_cast le_max_left 1 (s.attach.sup n₀)) hr
  have hmem : ∀ i : {i : ι // i ∈ s}, (n₀ i : ℝ) ≤ r := fun i ↦
    le_trans (Nat.cast_le.mpr ((Finset.le_sup (Finset.mem_attach s i)).trans (le_max_right 1 _)))
      hr
  have hf_nn : ∀ i ∈ s, 0 ≤ f i r := fun i hi ↦
    le_trans (mul_nonneg (hc₁ ⟨i, hi⟩).le (pow_nonneg (zero_le_one.trans hr1) _))
      (hbd ⟨i, hi⟩ r (hmem ⟨i, hi⟩)).1
  refine ⟨?_, ?_⟩
  · calc c₁ ⟨i_max, hi_max⟩ * r ^ s.sup' hs d
        = c₁ ⟨i_max, hi_max⟩ * r ^ d i_max := by rw [hd_max]
      _ ≤ f i_max r := (hbd ⟨i_max, hi_max⟩ r (hmem ⟨i_max, hi_max⟩)).1
      _ ≤ ∑ i ∈ s, f i r := Finset.single_le_sum hf_nn hi_max
  · calc ∑ i ∈ s, f i r = ∑ i ∈ s.attach, f i.1 r := (Finset.sum_attach s fun i ↦ f i r).symm
      _ ≤ ∑ i ∈ s.attach, c₂ i * r ^ d i.1 :=
        Finset.sum_le_sum fun i _ ↦ (hbd i r (hmem i)).2
      _ ≤ ∑ i ∈ s.attach, c₂ i * r ^ s.sup' hs d := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (Finset.le_sup' d i.2)) (hc₂ i).le
      _ = C₂ * r ^ s.sup' hs d := (Finset.sum_mul _ _ _).symm

/-- Sum of two functions with the same `BigTheta` asymptotic grows with that asymptotic. -/
theorem BigTheta.add {f₁ f₂ g : ℝ → ℝ} (h₁ : BigTheta f₁ g) (h₂ : BigTheta f₂ g) :
    BigTheta (fun r ↦ f₁ r + f₂ r) g := by
  obtain ⟨c₁, hc₁, c₂, hc₂, n₁, hn₁, hbd₁⟩ := h₁
  obtain ⟨d₁, hd₁, d₂, hd₂, n₂, _, hbd₂⟩ := h₂
  refine ⟨c₁ + d₁, add_pos hc₁ hd₁, c₂ + d₂, add_pos hc₂ hd₂, max n₁ n₂,
    lt_of_lt_of_le hn₁ (le_max_left n₁ n₂), fun r hr ↦ ?_⟩
  obtain ⟨h1lo, h1hi⟩ := hbd₁ r (le_trans (Nat.cast_le.mpr (le_max_left n₁ n₂)) hr)
  obtain ⟨h2lo, h2hi⟩ := hbd₂ r (le_trans (Nat.cast_le.mpr (le_max_right n₁ n₂)) hr)
  exact ⟨by linarith, by linarith⟩

/-- Pointwise multiplication preserves `BigTheta` on eventually nonnegative targets. -/
theorem BigTheta.mul {f₁ f₂ g₁ g₂ : ℝ → ℝ} (h₁ : BigTheta f₁ g₁) (h₂ : BigTheta f₂ g₂)
    (hg : ∃ n₃ : ℕ, ∀ r : ℝ, (n₃ : ℝ) ≤ r → 0 ≤ g₁ r ∧ 0 ≤ g₂ r) :
    BigTheta (fun r ↦ f₁ r * f₂ r) (fun r ↦ g₁ r * g₂ r) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, n₁, hn₁, hbd₁⟩ := h₁
  obtain ⟨d₁, hd₁, d₂, hd₂, n₂, _, hbd₂⟩ := h₂
  obtain ⟨n₃, hgnn⟩ := hg
  refine ⟨c₁ * d₁, mul_pos hc₁ hd₁, c₂ * d₂, mul_pos hc₂ hd₂, max n₁ (max n₂ n₃),
    lt_of_lt_of_le hn₁ (le_max_left _ _), fun r hr ↦ ?_⟩
  obtain ⟨h1lo, h1hi⟩ := hbd₁ r (le_trans (Nat.cast_le.mpr (le_max_left _ _)) hr)
  obtain ⟨h2lo, h2hi⟩ := hbd₂ r
    (le_trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _))) hr)
  obtain ⟨hg₁, hg₂⟩ := hgnn r
    (le_trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _))) hr)
  exact ⟨by calc c₁ * d₁ * (g₁ r * g₂ r) = (c₁ * g₁ r) * (d₁ * g₂ r) := by ring
      _ ≤ f₁ r * f₂ r :=
        mul_le_mul h1lo h2lo (mul_nonneg hd₁.le hg₂) (le_trans (mul_nonneg hc₁.le hg₁) h1lo),
    by calc f₁ r * f₂ r ≤ (c₂ * g₁ r) * (d₂ * g₂ r) :=
        mul_le_mul h1hi h2hi (le_trans (mul_nonneg hd₁.le hg₂) h2lo) (mul_nonneg hc₂.le hg₁)
      _ = c₂ * d₂ * (g₁ r * g₂ r) := by ring⟩

/-- Asymptotic $\Theta$-equivalence on natural-number sequences `f, g : ℕ → ℕ`. -/
def BigThetaNat (f g : ℕ → ℕ) : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ n₀ : ℕ, 0 < n₀ ∧
    ∀ k : ℕ, n₀ ≤ k → c₁ * (g k : ℝ) ≤ (f k : ℝ) ∧ (f k : ℝ) ≤ c₂ * (g k : ℝ)

/-- Definitional unfolding of `BigThetaNat`. -/
theorem bigThetaNat_def (f g : ℕ → ℕ) :
    BigThetaNat f g = (∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ n₀ : ℕ, 0 < n₀ ∧
      ∀ k : ℕ, n₀ ≤ k → c₁ * (g k : ℝ) ≤ (f k : ℝ) ∧ (f k : ℝ) ≤ c₂ * (g k : ℝ)) := rfl

/-- Logical characterization of `BigThetaNat`. -/
@[simp, grind =] theorem bigThetaNat_iff {f g : ℕ → ℕ} :
    BigThetaNat f g ↔ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ n₀ : ℕ, 0 < n₀ ∧
      ∀ k : ℕ, n₀ ≤ k → c₁ * (g k : ℝ) ≤ (f k : ℝ) ∧ (f k : ℝ) ≤ c₂ * (g k : ℝ) := Iff.rfl

/-- Equivalence between `BigThetaNat` and `BigTheta` of the floor extensions. -/
theorem bigThetaNat_iff_bigTheta_floor (f g : ℕ → ℕ) :
    BigThetaNat f g ↔ BigTheta (fun r : ℝ ↦ (f ⌊r⌋₊ : ℝ)) (fun r : ℝ ↦ (g ⌊r⌋₊ : ℝ)) := by
  refine ⟨fun ⟨c₁, hc₁, c₂, hc₂, n₀, hn₀, hbd⟩ ↦ ⟨c₁, hc₁, c₂, hc₂, n₀, hn₀, fun r hr ↦
      hbd ⌊r⌋₊ ((Nat.le_floor_iff (le_trans (Nat.cast_nonneg n₀) hr)).mpr hr)⟩,
    fun ⟨c₁, hc₁, c₂, hc₂, n₀, hn₀, hbd⟩ ↦ ⟨c₁, hc₁, c₂, hc₂, n₀, hn₀, fun k hk ↦ ?_⟩⟩
  simpa only [Nat.floor_natCast] using hbd (k : ℝ) (Nat.cast_le.mpr hk)

/-- Reflexivity of `BigThetaNat`. -/
theorem BigThetaNat.refl (f : ℕ → ℕ) : BigThetaNat f f :=
  (bigThetaNat_iff_bigTheta_floor f f).mpr (BigTheta.refl _)

/-- Symmetry of `BigThetaNat`. -/
theorem BigThetaNat.symm {f g : ℕ → ℕ} (h : BigThetaNat f g) : BigThetaNat g f :=
  (bigThetaNat_iff_bigTheta_floor g f).mpr ((bigThetaNat_iff_bigTheta_floor f g).mp h).symm

/-- Transitivity of `BigThetaNat`. -/
theorem BigThetaNat.trans {f g h : ℕ → ℕ} (hfg : BigThetaNat f g) (hgh : BigThetaNat g h) :
    BigThetaNat f h :=
  (bigThetaNat_iff_bigTheta_floor f h).mpr
    (((bigThetaNat_iff_bigTheta_floor f g).mp hfg).trans
      ((bigThetaNat_iff_bigTheta_floor g h).mp hgh))

/-- `BigThetaNat` is invariant under eventual equality in the first argument. -/
theorem BigThetaNat.congr_left {f₁ f₂ g : ℕ → ℕ}
    (h : ∃ n₁ : ℕ, ∀ k : ℕ, n₁ ≤ k → f₁ k = f₂ k) : BigThetaNat f₁ g ↔ BigThetaNat f₂ g := by
  obtain ⟨n₁, heq⟩ := h
  rw [bigThetaNat_iff_bigTheta_floor, bigThetaNat_iff_bigTheta_floor]
  exact BigTheta.congr_left ⟨n₁, fun r hr ↦
    by rw [heq ⌊r⌋₊ ((Nat.le_floor_iff (le_trans (Nat.cast_nonneg n₁) hr)).mpr hr)]⟩

/-- `BigThetaNat` is invariant under eventual equality in the second argument. -/
theorem BigThetaNat.congr_right {f g₁ g₂ : ℕ → ℕ}
    (h : ∃ n₁ : ℕ, ∀ k : ℕ, n₁ ≤ k → g₁ k = g₂ k) : BigThetaNat f g₁ ↔ BigThetaNat f g₂ :=
  ⟨fun hfg ↦ (BigThetaNat.congr_left (g := f) h).mp hfg.symm |>.symm,
   fun hfg ↦ (BigThetaNat.congr_left (g := f) h).mpr hfg.symm |>.symm⟩

/-- Pointwise multiplication preserves `BigThetaNat`. -/
theorem BigThetaNat.mul {f₁ f₂ g₁ g₂ : ℕ → ℕ}
    (h₁ : BigThetaNat f₁ g₁) (h₂ : BigThetaNat f₂ g₂) :
    BigThetaNat (fun k ↦ f₁ k * f₂ k) (fun k ↦ g₁ k * g₂ k) := by
  rw [bigThetaNat_iff_bigTheta_floor] at h₁ h₂ ⊢
  simpa only [Nat.cast_mul] using
    BigTheta.mul h₁ h₂ ⟨0, fun _ _ ↦ ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩⟩

/-- Pointwise addition preserves `BigThetaNat`. -/
theorem BigThetaNat.add {f₁ f₂ g : ℕ → ℕ} (h₁ : BigThetaNat f₁ g) (h₂ : BigThetaNat f₂ g) :
    BigThetaNat (fun k ↦ f₁ k + f₂ k) g := by
  rw [bigThetaNat_iff_bigTheta_floor] at h₁ h₂ ⊢
  simpa only [Nat.cast_add] using BigTheta.add h₁ h₂

/-- Extending `BigThetaNat f (fun k ↦ k ^ d)` by `⌊r⌋₊` yields `BigTheta` with `r ^ d`. -/
theorem bigTheta_floor_of_bigThetaNat_pow {f : ℕ → ℕ} {d : ℕ}
    (h : BigThetaNat f (fun k ↦ k ^ d)) :
    BigTheta (fun r : ℝ ↦ (f ⌊r⌋₊ : ℝ)) (fun r ↦ r ^ d) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, n₀, hn₀, hbd⟩ := h
  refine ⟨c₁ / (2 : ℝ) ^ d, div_pos hc₁ (pow_pos zero_lt_two d), c₂, hc₂, n₀, hn₀,
    fun r hr ↦ ?_⟩
  have hr0 : 0 ≤ r := le_trans (Nat.cast_nonneg n₀) hr
  have hk_ge : n₀ ≤ ⌊r⌋₊ := (Nat.le_floor_iff hr0).mpr hr
  have hk_ge1 : (1 : ℝ) ≤ (⌊r⌋₊ : ℝ) := by exact_mod_cast lt_of_lt_of_le hn₀ hk_ge
  have hr_le_two_k : r ≤ 2 * (⌊r⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one r, hk_ge1]
  have hpow_lo : (r / 2) ^ d ≤ (⌊r⌋₊ : ℝ) ^ d :=
    pow_le_pow_left₀ (div_nonneg hr0 zero_le_two) (by linarith) d
  have hpow_hi : (⌊r⌋₊ : ℝ) ^ d ≤ r ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hr0) d
  obtain ⟨hlo, hhi⟩ := hbd ⌊r⌋₊ hk_ge
  simp only [Nat.cast_pow] at hlo hhi
  exact ⟨by calc c₁ / (2 : ℝ) ^ d * r ^ d = c₁ * (r / 2) ^ d := by rw [div_pow]; ring
      _ ≤ c₁ * (⌊r⌋₊ : ℝ) ^ d := mul_le_mul_of_nonneg_left hpow_lo hc₁.le
      _ ≤ (f ⌊r⌋₊ : ℝ) := hlo,
    hhi.trans (mul_le_mul_of_nonneg_left hpow_hi hc₂.le)⟩

/-- Equivalence between `BigThetaNat f (fun k ↦ k ^ d)` and `BigTheta` of its floor extension. -/
theorem bigThetaNat_pow_iff_bigTheta_floor (f : ℕ → ℕ) (d : ℕ) :
    BigThetaNat f (fun k ↦ k ^ d) ↔ BigTheta (fun r : ℝ ↦ (f ⌊r⌋₊ : ℝ)) (fun r ↦ r ^ d) := by
  refine ⟨bigTheta_floor_of_bigThetaNat_pow, fun ⟨c₁, hc₁, c₂, hc₂, n₀, hn₀, hbd⟩ ↦
    ⟨c₁, hc₁, c₂, hc₂, n₀, hn₀, fun k hk ↦ ?_⟩⟩
  simpa only [Nat.floor_natCast, Nat.cast_pow] using hbd (k : ℝ) (Nat.cast_le.mpr hk)

/-- Nonempty finite sums of `ℕ → ℕ` sequences of polynomial `BigThetaNat`-growth grow as
`k ^ max d_i`. -/
theorem BigThetaNat.sum_finset_pow {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℕ → ℕ} {d : ι → ℕ} (hf : ∀ i ∈ s, BigThetaNat (f i) (fun k ↦ k ^ d i)) :
    BigThetaNat (fun k ↦ ∑ i ∈ s, f i k) (fun k ↦ k ^ (s.sup' hs d)) := by
  rw [bigThetaNat_pow_iff_bigTheta_floor]
  have hsum : BigTheta (fun r : ℝ ↦ ∑ i ∈ s, (f i ⌊r⌋₊ : ℝ)) (fun r ↦ r ^ (s.sup' hs d)) :=
    BigTheta.sum_finset_pow hs fun i hi ↦ (bigThetaNat_pow_iff_bigTheta_floor (f i) (d i)).mp
      (hf i hi)
  simpa only [Nat.cast_sum] using hsum

private lemma one_le_floor_of_one_le {r : ℝ} (hr : 1 ≤ r) : 1 ≤ ⌊r⌋₊ :=
  (Nat.le_floor_iff (zero_le_one.trans hr)).mpr (by simpa using hr)

/-- Extending `BigThetaNat f (fun k ↦ k ^ d)` by `max 1 ⌊r⌋₊` yields `BigTheta` with `r ^ d`. -/
theorem bigTheta_max_floor_of_bigThetaNat_pow {f : ℕ → ℕ} {d : ℕ}
    (h : BigThetaNat f (fun k ↦ k ^ d)) :
    BigTheta (fun r : ℝ ↦ (f (max 1 ⌊r⌋₊) : ℝ)) (fun r ↦ r ^ d) :=
  (BigTheta.congr_left ⟨1, fun r hr ↦ by
    rw [max_eq_right (one_le_floor_of_one_le (by simpa using hr))]⟩).mp
    (bigTheta_floor_of_bigThetaNat_pow h)

/-- Equivalence between `BigThetaNat f (fun k ↦ k ^ d)` and `BigTheta` via `max 1 ⌊r⌋₊`. -/
theorem bigThetaNat_pow_iff_bigTheta_max_floor (f : ℕ → ℕ) (d : ℕ) :
    BigThetaNat f (fun k ↦ k ^ d) ↔
      BigTheta (fun r : ℝ ↦ (f (max 1 ⌊r⌋₊) : ℝ)) (fun r ↦ r ^ d) := by
  rw [bigThetaNat_pow_iff_bigTheta_floor]
  exact (BigTheta.congr_left ⟨1, fun r hr ↦ by
    rw [max_eq_right (one_le_floor_of_one_le (by simpa using hr))]⟩).symm

private lemma quasiEquiv_nat_extension_pow {f : ℕ → ℕ} {d : ℕ} (F : ℝ → ℝ)
    (h : BigThetaNat f (fun k ↦ k ^ d)) (hF1 : ∀ r : ℝ, 1 ≤ r → F r = (f ⌊r⌋₊ : ℝ))
    (hF0 : ∀ r : ℝ, 0 ≤ r → r < 1 → F r ≤ ((max (f 0) (f 1) : ℕ) : ℝ)) :
    QuasiEquiv F (fun r ↦ r ^ d) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, n₀, hn₀, hbd⟩ := h
  let M : ℕ := max (max (f 0) (f 1)) ((Finset.Icc 1 n₀).sup f)
  let B : ℝ := max (M : ℝ) 1; let C : ℝ := max c₂ 1
  let B' : ℝ := max (n₀ : ℝ) 1; let C' : ℝ := max c₁⁻¹ 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC1 : 1 ≤ C := le_max_right c₂ 1
  have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC'1 : 1 ≤ C' := le_max_right c₁⁻¹ 1
  refine ⟨⟨B, hB, C, lt_of_lt_of_le zero_lt_one hC1, fun r hr ↦ ?_⟩,
    ⟨B', hB', C', lt_of_lt_of_le zero_lt_one hC'1, fun r hr ↦ ?_⟩⟩
  · have hpow_nn : 0 ≤ (C * r + B) ^ d := by positivity
    have hc_nn : 0 ≤ C := zero_le_one.trans hC1
    by_cases hr1 : r < 1
    · have hM_bd : max (f 0) (f 1) ≤ M := le_max_left (max (f 0) (f 1)) ((Finset.Icc 1 n₀).sup f)
      have hM0 : F r ≤ B := (hF0 r hr hr1).trans
        (((Nat.cast_le (α := ℝ)).mpr hM_bd).trans (le_max_left (M : ℝ) 1))
      linarith [mul_nonneg hc_nn hpow_nn]
    · have hr_ge1 : 1 ≤ r := not_lt.mp hr1
      rw [hF1 r hr_ge1]
      by_cases hlt : ⌊r⌋₊ < n₀
      · have hsup : f ⌊r⌋₊ ≤ (Finset.Icc 1 n₀).sup f :=
          Finset.le_sup (Finset.mem_Icc.mpr ⟨one_le_floor_of_one_le hr_ge1, hlt.le⟩)
        have hM_le : (f ⌊r⌋₊ : ℝ) ≤ B :=
          ((Nat.cast_le (α := ℝ)).mpr (hsup.trans (le_max_right _ _))).trans
            (le_max_left (M : ℝ) 1)
        linarith [mul_nonneg hc_nn hpow_nn]
      · have hhi := (hbd ⌊r⌋₊ (le_of_not_gt hlt)).2
        rw [Nat.cast_pow] at hhi
        have hle_r : (⌊r⌋₊ : ℝ) ≤ C * r + B := by
          have := Nat.floor_le hr; have := le_mul_of_one_le_left hr hC1; linarith
        calc (f ⌊r⌋₊ : ℝ) ≤ c₂ * (⌊r⌋₊ : ℝ) ^ d := hhi
          _ ≤ C * (C * r + B) ^ d := mul_le_mul (le_max_left c₂ 1)
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hle_r d)
              (pow_nonneg (Nat.cast_nonneg _) _) hc_nn
          _ ≤ C * (C * r + B) ^ d + B := le_add_of_nonneg_right hB.le
  · let u : ℝ := C' * r + B'
    have hc'r : 0 ≤ C' * r := mul_nonneg (zero_le_one.trans hC'1) hr
    have hu1 : 1 ≤ u := by dsimp only [u]; linarith [le_max_right (n₀ : ℝ) 1]
    have hu_ge : (n₀ : ℝ) ≤ u := by dsimp only [u]; linarith [le_max_left (n₀ : ℝ) 1]
    have hfl_ge : n₀ ≤ ⌊u⌋₊ := (Nat.le_floor_iff (le_trans (Nat.cast_nonneg n₀) hu_ge)).mpr hu_ge
    have hr_le_fl : r ≤ (⌊u⌋₊ : ℝ) := by
      have := le_mul_of_one_le_left hr hC'1
      have : (1 : ℝ) ≤ B' := le_max_right (n₀ : ℝ) 1
      linarith [Nat.lt_floor_add_one u]
    have hlo := (hbd ⌊u⌋₊ hfl_ge).1; rw [Nat.cast_pow] at hlo
    have hle_inv : (⌊u⌋₊ : ℝ) ^ d ≤ c₁⁻¹ * (f ⌊u⌋₊ : ℝ) := by
      calc (⌊u⌋₊ : ℝ) ^ d = c₁⁻¹ * (c₁ * (⌊u⌋₊ : ℝ) ^ d) :=
          (inv_mul_cancel_left₀ hc₁.ne' _).symm
        _ ≤ c₁⁻¹ * (f ⌊u⌋₊ : ℝ) := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hc₁.le)
    rw [hF1 u hu1]
    calc r ^ d ≤ (⌊u⌋₊ : ℝ) ^ d := pow_le_pow_left₀ hr hr_le_fl d
      _ ≤ c₁⁻¹ * (f ⌊u⌋₊ : ℝ) := hle_inv
      _ ≤ C' * (f ⌊u⌋₊ : ℝ) := mul_le_mul_of_nonneg_right (le_max_left c₁⁻¹ 1) (Nat.cast_nonneg _)
      _ ≤ C' * (f ⌊u⌋₊ : ℝ) + B' := le_add_of_nonneg_right hB'.le

/-- Any sequence `f : ℕ → ℕ` with `BigThetaNat f (fun k ↦ k ^ d)` has
`fun r ↦ (f (max 1 ⌊r⌋₊) : ℝ)` quasi-equivalent to `fun r ↦ r ^ d`. -/
theorem quasiEquiv_pow_of_bigThetaNat_pow {f : ℕ → ℕ} {d : ℕ}
    (h : BigThetaNat f (fun k ↦ k ^ d)) :
    QuasiEquiv (fun r : ℝ ↦ (f (max 1 ⌊r⌋₊) : ℝ)) (fun r ↦ r ^ d) :=
  quasiEquiv_nat_extension_pow (fun r : ℝ ↦ (f (max 1 ⌊r⌋₊) : ℝ)) h
    (fun _ hr1 ↦ by rw [max_eq_right (one_le_floor_of_one_le hr1)])
    (fun _ _ hr1 ↦ by
      rw [Nat.floor_eq_zero.mpr hr1, max_eq_left zero_le_one]
      exact (Nat.cast_le (α := ℝ)).mpr (le_max_right (f 0) (f 1)))

/-- Variant of `quasiEquiv_pow_of_bigThetaNat_pow` for `fun r ↦ (f ⌊r⌋₊ : ℝ)`. -/
theorem quasiEquiv_floor_pow_of_bigThetaNat_pow {f : ℕ → ℕ} {d : ℕ}
    (h : BigThetaNat f (fun k ↦ k ^ d)) :
    QuasiEquiv (fun r : ℝ ↦ (f ⌊r⌋₊ : ℝ)) (fun r ↦ r ^ d) :=
  quasiEquiv_nat_extension_pow (fun r : ℝ ↦ (f ⌊r⌋₊ : ℝ)) h (fun _ _ ↦ rfl)
    (fun _ _ hr1 ↦ by
      rw [Nat.floor_eq_zero.mpr hr1]
      exact (Nat.cast_le (α := ℝ)).mpr (le_max_left (f 0) (f 1)))

end Asymptotics

/-! ### Relating Big-Theta and Quasi-Equivalence (Lemma 1.6 and Remark 1.7) -/

section Lemma16

/-- For nonnegative non-decreasing functions on `[0, ∞)`, `BigTheta f g` implies `QuasiEquiv f g`.
-/
theorem quasiEquiv_of_bigTheta {f g : ℝ → ℝ}
    (hf_nonneg : ∀ r ≥ 0, 0 ≤ f r) (hg_nonneg : ∀ r ≥ 0, 0 ≤ g r)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hg_mono : MonotoneOn g (Set.Ici 0))
    (h : BigTheta f g) : QuasiEquiv f g := by
  have ⟨_, _, c₂, hc₂, n₀, _, hbd⟩ := h
  have ⟨_, _, c₁', hc₁', n₁, _, hbd'⟩ := h.symm
  exact ⟨QuasiDom.of_eventually_le_nonneg_monotone hg_nonneg hf_mono hg_mono
      ⟨c₂, hc₂, n₀, Nat.cast_nonneg _, fun r hr ↦ (hbd r hr).2⟩,
    QuasiDom.of_eventually_le_nonneg_monotone hf_nonneg hg_mono hf_mono
      ⟨c₁', hc₁', n₁, Nat.cast_nonneg _, fun r hr ↦ (hbd' r hr).2⟩⟩

/-- Converse of `quasiEquiv_of_bigTheta` for polynomial growth under the sharp condition
`0 < k ∨ ∃ r₀ ≥ 0, 0 < f r₀`. -/
theorem bigTheta_pow_of_quasiEquiv {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ici 0))
    (k : ℕ) (hk : 0 < k ∨ ∃ r₀ ≥ 0, 0 < f r₀) (heq : QuasiEquiv f (fun r ↦ r ^ k)) :
    BigTheta f (fun r ↦ r ^ k) := by
  obtain ⟨⟨b, hb, c, hc, hfg⟩, ⟨b', hb', c', hc', hgf⟩⟩ := heq
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · obtain ⟨r₀, hr₀_nn, hfr₀⟩ := hk.resolve_left (Nat.lt_irrefl 0)
    let n₀ : ℕ := max 1 ⌈r₀⌉₊
    refine ⟨f r₀, hfr₀, c + b, add_pos hc hb, n₀, lt_of_lt_of_le zero_lt_one (le_max_left 1 _),
      fun r hr ↦ ?_⟩
    have hr_nn : 0 ≤ r := le_trans (Nat.cast_nonneg n₀) hr
    have hr₀_le : r₀ ≤ r := le_trans ((Nat.le_ceil r₀).trans
      (Nat.cast_le.mpr (le_max_right 1 _))) hr
    exact ⟨by simpa only [pow_zero, mul_one] using hf_mono hr₀_nn (Set.mem_Ici.mpr hr_nn) hr₀_le,
      by simpa only [pow_zero, mul_one] using hfg r hr_nn⟩
  · let A : ℝ := 2 * c'; let d₁ : ℝ := 1 / (2 * c' * A ^ k); let d₂ : ℝ := c * (c + 1) ^ k + 1
    let T : ℝ := max 1 (max b (max (2 * b') (2 * b' * A ^ k)))
    let n₀ : ℕ := max 1 ⌈T⌉₊
    have hA_pos : 0 < A := by positivity
    refine ⟨d₁, by positivity, d₂, by positivity, n₀,
      lt_of_lt_of_le zero_lt_one (le_max_left 1 _), fun r hr ↦ ?_⟩
    have hT_le : T ≤ r :=
      le_trans (Nat.le_ceil T) (le_trans (Nat.cast_le.mpr (le_max_right 1 _)) hr)
    have hr1 : 1 ≤ r := le_trans (le_max_left 1 _) hT_le
    have hrb : b ≤ r := le_trans (le_trans (le_max_left b _) (le_max_right 1 _)) hT_le
    have hr2b' : 2 * b' ≤ r := le_trans (le_trans (le_max_left (2 * b') _)
      (le_trans (le_max_right b _) (le_max_right 1 _))) hT_le
    have hrA : 2 * b' * A ^ k ≤ r := le_trans (le_trans (le_max_right (2 * b') _)
      (le_trans (le_max_right b _) (le_max_right 1 _))) hT_le
    have hr_le_rk : r ≤ r ^ k := le_self_pow₀ hr1 hk_pos.ne'
    refine ⟨?_, ?_⟩
    · let u : ℝ := (r - b') / c'
      have hu0 : 0 ≤ u := div_nonneg (by linarith) hc'.le
      have hcu : c' * u + b' = r := by
        dsimp only [u]; rw [mul_div_cancel₀ _ hc'.ne', sub_add_cancel]
      have hgf_u := hgf u hu0; rw [hcu] at hgf_u; dsimp only at hgf_u
      have hu_ge : r / A ≤ u := by
        dsimp only [u, A]; rw [div_le_div_iff₀ hA_pos hc']; nlinarith
      have hpow_u : (r / A) ^ k ≤ u ^ k := pow_le_pow_left₀ (by positivity) hu_ge k
      have hb'_le : b' ≤ r ^ k / (2 * A ^ k) := by
        rw [le_div_iff₀ (by positivity)]; linarith [hrA]
      have hsub : r ^ k / (2 * A ^ k) ≤ u ^ k - b' := by
        calc r ^ k / (2 * A ^ k) = r ^ k / A ^ k - r ^ k / (2 * A ^ k) := by ring
          _ ≤ u ^ k - b' := sub_le_sub ((div_pow r A k) ▸ hpow_u) hb'_le
      calc d₁ * r ^ k = (r ^ k / (2 * A ^ k)) / c' := by dsimp only [d₁]; ring
        _ ≤ (u ^ k - b') / c' := div_le_div_of_nonneg_right hsub hc'.le
        _ ≤ f r := (div_le_iff₀ hc').mpr (by linarith)
    · have hpow_hi : (c * r + b) ^ k ≤ ((c + 1) * r) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith) k
      have hb_pow : b ≤ r ^ k := hrb.trans hr_le_rk
      calc f r ≤ c * (c * r + b) ^ k + b := hfg r (zero_le_one.trans hr1)
        _ ≤ c * ((c + 1) * r) ^ k + r ^ k := by gcongr
        _ = d₂ * r ^ k := by dsimp only [d₂]; rw [mul_pow]; ring

/-- Polynomial powers `r ↦ r ^ k` and `r ↦ r ^ l` are quasi-equivalent iff `k = l`. -/
theorem QuasiEquiv.pow_eq_iff {k l : ℕ} :
    QuasiEquiv (fun r : ℝ ↦ r ^ k) (fun r : ℝ ↦ r ^ l) ↔ k = l := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ QuasiEquiv.refl (fun _ hx _ _ hxy ↦ pow_le_pow_left₀ hx hxy _)⟩
  exact BigTheta.pow_eq_iff.mp (bigTheta_pow_of_quasiEquiv
    (fun _ hx _ _ hxy ↦ pow_le_pow_left₀ hx hxy k) l (Or.inr ⟨1, zero_le_one, by simp⟩) h)

/-- Counterexample showing the necessity of `0 < k ∨ ∃ r₀ ≥ 0, 0 < f r₀` in
`bigTheta_pow_of_quasiEquiv`. -/
theorem zero_quasiEquiv_pow_zero_and_not_bigTheta :
    let f : ℝ → ℝ := fun _ ↦ 0
    (∀ r ≥ 0, 0 ≤ f r) ∧ MonotoneOn f (Set.Ici 0) ∧
      QuasiEquiv f (fun r ↦ r ^ (0 : ℕ)) ∧ ¬ BigTheta f (fun r ↦ r ^ (0 : ℕ)) := by
  refine ⟨fun _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl,
    ⟨⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ ↦ by norm_num⟩,
     ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ ↦ by norm_num⟩⟩, ?_⟩
  rintro ⟨c₁, hc₁, _, _, n₀, _, hbd⟩
  have hlo := (hbd (n₀ : ℝ) le_rfl).1; dsimp only at hlo; rw [pow_zero, mul_one] at hlo; linarith

/-- Exponential growth `r ↦ (2 : ℝ) ^ r` and `r ↦ (3 : ℝ) ^ r` are quasi-equivalent. -/
theorem quasiEquiv_two_rpow_three_rpow :
    QuasiEquiv (fun r : ℝ ↦ (2 : ℝ) ^ r) (fun r : ℝ ↦ (3 : ℝ) ^ r) := by
  refine ⟨⟨1, zero_lt_one, 1, zero_lt_one, fun r hr ↦ ?_⟩, ?_⟩
  · have h23 : (2 : ℝ) ^ r ≤ (3 : ℝ) ^ r := Real.rpow_le_rpow (by norm_num) (by norm_num) hr
    have h33 : (3 : ℝ) ^ r ≤ (3 : ℝ) ^ (1 * r + 1) := by
      rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  · let c : ℝ := Real.log 3 / Real.log 2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hc_ge1 : 1 ≤ c := (one_le_div hlog2).mpr (Real.log_le_log (by norm_num) (by norm_num))
    refine ⟨1, zero_lt_one, c, lt_of_lt_of_le zero_lt_one hc_ge1, fun r _ ↦ ?_⟩
    have h3_eq : (2 : ℝ) ^ c = 3 := by
      rw [Real.rpow_def_of_pos (by norm_num),
        show Real.log 2 * c = Real.log 3 by dsimp only [c]; field_simp [hlog2.ne']]
      exact Real.exp_log (by norm_num)
    have h3r : (3 : ℝ) ^ r = (2 : ℝ) ^ (c * r) :=
      calc (3 : ℝ) ^ r = ((2 : ℝ) ^ c) ^ r := by rw [h3_eq]
        _ = (2 : ℝ) ^ (c * r) := (Real.rpow_mul (by norm_num) c r).symm
    have hpow_le : (2 : ℝ) ^ (c * r) ≤ (2 : ℝ) ^ (c * r + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hmul : (2 : ℝ) ^ (c * r + 1) ≤ c * (2 : ℝ) ^ (c * r + 1) :=
      le_mul_of_one_le_left (Real.rpow_nonneg (by norm_num) _) hc_ge1
    linarith

/-- Exponential growth `r ↦ (2 : ℝ) ^ r` and `r ↦ (3 : ℝ) ^ r` are not `BigTheta`. -/
theorem not_bigTheta_two_rpow_three_rpow :
    ¬ BigTheta (fun r : ℝ ↦ (2 : ℝ) ^ r) (fun r : ℝ ↦ (3 : ℝ) ^ r) := by
  rintro ⟨c₁, hc₁, _, _, n₀, _, hbd⟩
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hc₁ (by norm_num : (2 / 3 : ℝ) < 1)
  let k : ℕ := max m n₀
  have hlo := (hbd (k : ℝ) (Nat.cast_le.mpr (le_max_right m n₀))).1
  dsimp only at hlo; rw [Real.rpow_natCast, Real.rpow_natCast] at hlo
  have hle_div : c₁ ≤ (2 / 3 : ℝ) ^ k := by
    rw [div_pow, le_div_iff₀ (pow_pos (by norm_num) k)]; exact hlo
  have hpow_mono : (2 / 3 : ℝ) ^ k ≤ (2 / 3 : ℝ) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left m n₀)
  linarith

end Lemma16

/-! ### Independence of the Finite Generating Set (Lemma 1.8 and Corollaries 1.9–1.10) -/

section GeneratingSetIndependence

variable {G : Type*} [Group G]

/-- The set $V^S(r) = \{x \in R \mid L(x) \cap B_G^S(r) \neq \emptyset\}$ of elements of `R`
whose fiber `L x` meets the radius-`r` closed ball around `1`. -/
def vSet (S : Finset G) (R : Set G) (L : G → Set G) (r : ℝ) : Set G :=
  {x ∈ R | (L x ∩ (Group.symmUnit (S : Set G) ^ ⌊r⌋₊)).Nonempty}

/-- Definitional unfolding of `vSet`. -/
theorem vSet_def (S : Finset G) (R : Set G) (L : G → Set G) (r : ℝ) :
    vSet S R L r = {x ∈ R | (L x ∩ (Group.symmUnit (S : Set G) ^ ⌊r⌋₊)).Nonempty} := rfl

/-- Membership characterization for `vSet`. -/
@[simp, grind =] theorem mem_vSet_iff {S : Finset G} {R : Set G} {L : G → Set G} {r : ℝ} {x : G} :
    x ∈ vSet S R L r ↔ x ∈ R ∧ (L x ∩ (Group.symmUnit (S : Set G) ^ ⌊r⌋₊)).Nonempty := Iff.rfl

/-- Finset-ball characterization of `vSet` under `[DecidableEq G]`. -/
theorem vSet_eq_closedBall [DecidableEq G] (S : Finset G) (R : Set G) (L : G → Set G) (r : ℝ) :
    vSet S R L r = {x ∈ R | (L x ∩ (closedBall S r : Set G)).Nonempty} := by
  ext x; simp only [mem_vSet_iff, Set.mem_ofPred_eq, closedBall_def, Group.coe_wordBall]

/-- Monotonicity of `vSet` in the radius `r`. -/
theorem vSet_mono (S : Finset G) (R : Set G) (L : G → Set G) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    vSet S R L r₁ ⊆ vSet S R L r₂ := fun _ ⟨hxR, y, hyL, hyB⟩ ↦
  ⟨hxR, y, hyL, Group.symmUnit_pow_mono (Nat.floor_mono h) hyB⟩

/-- `vSet` depends only on `⌊r⌋₊`. -/
theorem vSet_floor (S : Finset G) (R : Set G) (L : G → Set G) (r : ℝ) :
    vSet S R L (⌊r⌋₊ : ℝ) = vSet S R L r := by
  rw [vSet_def, vSet_def, Nat.floor_natCast]

/-- Cardinality function `#V^S(r)` as a real-valued function on `ℝ`. -/
noncomputable def vCard (S : Finset G) (R : Set G) (L : G → Set G) (r : ℝ) : ℝ :=
  ((vSet S R L r).ncard : ℝ)

/-- Definitional unfolding of `vCard`. -/
theorem vCard_def (S : Finset G) (R : Set G) (L : G → Set G) (r : ℝ) :
    vCard S R L r = ((vSet S R L r).ncard : ℝ) := rfl

/-- Nonnegativity of `vCard`. -/
theorem vCard_nonneg (S : Finset G) (R : Set G) (L : G → Set G) (r : ℝ) :
    0 ≤ vCard S R L r := Nat.cast_nonneg _

/-- `vCard` depends only on `⌊r⌋₊`. -/
theorem vCard_floor (S : Finset G) (R : Set G) (L : G → Set G) (r : ℝ) :
    vCard S R L (⌊r⌋₊ : ℝ) = vCard S R L r := by
  rw [vCard_def, vCard_def, vSet_floor]

/-- Monotonicity of `vCard S R L` on `[0, ∞)` when `vSet S R L n` is finite for all `n : ℕ`. -/
theorem monotoneOn_vCard (S : Finset G) (R : Set G) (L : G → Set G)
    (hfin : ∀ n : ℕ, (vSet S R L n).Finite) : MonotoneOn (vCard S R L) (Set.Ici 0) := by
  intro r₁ _ r₂ _ hr
  rw [vCard_def, vCard_def]
  have hfin₂ : (vSet S R L r₂).Finite := by rw [← vSet_floor S R L r₂]; exact hfin ⌊r₂⌋₊
  exact Nat.cast_le.mpr (Set.ncard_le_ncard (vSet_mono S R L hr) hfin₂)

private lemma exists_symmUnit_pow_subset_of_generating {S T : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ K : ℕ, 0 < K ∧ ∀ r : ℝ,
      Group.symmUnit (T : Set G) ^ ⌊r⌋₊ ⊆ Group.symmUnit (S : Set G) ^ ⌊(K : ℝ) * r⌋₊ := by
  let K : ℕ := max (T.sup (Group.wordLength (S : Set G))) 1
  have hsub : Group.symmUnit (T : Set G) ⊆ Group.symmUnit (S : Set G) ^ K := fun x hx ↦ by
    rcases Group.mem_symmUnit_iff.mp hx with hT | hTinv | rfl
    · exact Group.mem_symmUnit_pow_of_wordLength_le (hS ▸ Subgroup.mem_top x)
        ((Finset.le_sup (f := Group.wordLength (S : Set G)) hT).trans (le_max_left _ _))
    · refine Group.mem_symmUnit_pow_of_wordLength_le (hS ▸ Subgroup.mem_top x) ?_
      rw [← Group.wordLength_inv (S : Set G) x]
      exact (Finset.le_sup (f := Group.wordLength (S : Set G)) hTinv).trans (le_max_left _ _)
    · exact Group.symmUnit_pow_mono (Nat.zero_le K) (by simp)
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun r x hx ↦ ?_⟩
  have hpow : x ∈ Group.symmUnit (S : Set G) ^ (K * ⌊r⌋₊) := by
    rw [pow_mul]; exact Set.pow_subset_pow_left hsub hx
  have hfl : K * ⌊r⌋₊ ≤ ⌊(K : ℝ) * r⌋₊ := by
    rcases le_or_gt 0 r with hr | hr
    · rw [Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg K) hr), Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le hr) (Nat.cast_nonneg K)
    · rw [Nat.floor_of_nonpos hr.le, mul_zero]; exact Nat.zero_le _
  exact Group.symmUnit_pow_mono hfl hpow

/-- Finiteness of `vSet S R L n` transfers to any other finite generating set `T`. -/
theorem vSet_finite_of_generating {S T : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (R : Set G) (L : G → Set G)
    (hfin : ∀ n : ℕ, (vSet S R L n).Finite) : ∀ n : ℕ, (vSet T R L n).Finite := by
  obtain ⟨K, _, hKT⟩ := exists_symmUnit_pow_subset_of_generating (S := S) (T := T) hS
  intro n
  exact (hfin (K * n)).subset fun x ⟨hxR, y, hyL, hyB⟩ ↦
    ⟨hxR, y, hyL, by simpa only [← Nat.cast_mul, Nat.floor_natCast] using hKT (n : ℝ) hyB⟩

private lemma vCard_quasiDom_of_generating {S T : Finset G}
    (hT : Subgroup.closure (T : Set G) = ⊤) (R : Set G) (L : G → Set G)
    (hfinT : ∀ n : ℕ, (vSet T R L n).Finite) : QuasiDom (vCard S R L) (vCard T R L) := by
  obtain ⟨K, hK, hsub_pow⟩ := exists_symmUnit_pow_subset_of_generating (S := T) (T := S) hT
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  refine ⟨1, zero_lt_one, (K : ℝ), Nat.cast_pos.mpr hK, fun r hr ↦ ?_⟩
  have hsub : vSet S R L r ⊆ vSet T R L ((K : ℝ) * r + 1) := fun x ⟨hxR, y, hyL, hyB⟩ ↦
    ⟨hxR, y, hyL, Group.symmUnit_pow_mono (Nat.floor_mono (by linarith)) (hsub_pow r hyB)⟩
  have hfin_target : (vSet T R L ((K : ℝ) * r + 1)).Finite := by rw [← vSet_floor]; exact hfinT _
  have hncard : vCard S R L r ≤ vCard T R L ((K : ℝ) * r + 1) := by
    rw [vCard_def, vCard_def]; exact Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin_target)
  linarith [le_mul_of_one_le_left (vCard_nonneg T R L ((K : ℝ) * r + 1)) hK_ge1]

/-- If `S` and `T` are finite generating sets of `G` and `vSet S R L n` is finite for all
`n : ℕ`, then `QuasiEquiv (vCard S R L) (vCard T R L)`. -/
theorem vCard_quasiEquiv_of_generating {S T : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (hT : Subgroup.closure (T : Set G) = ⊤)
    (R : Set G) (L : G → Set G) (hfin : ∀ n : ℕ, (vSet S R L n).Finite) :
    QuasiEquiv (vCard S R L) (vCard T R L) :=
  ⟨vCard_quasiDom_of_generating hT R L (vSet_finite_of_generating hS R L hfin),
   vCard_quasiDom_of_generating hS R L hfin⟩

/-- Polynomial `BigTheta`-growth of `vCard` is independent of the finite generating set. -/
theorem vCard_bigTheta_pow_of_generating {S T : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (hT : Subgroup.closure (T : Set G) = ⊤)
    (R : Set G) (L : G → Set G) (k : ℕ) (hθ : BigTheta (vCard S R L) (fun r ↦ r ^ k)) :
    BigTheta (vCard T R L) (fun r ↦ r ^ k) := by
  have ⟨c₁, hc₁, _, _, n₀, hn₀, hbd⟩ := hθ
  have hfinS : ∀ n : ℕ, (vSet S R L n).Finite := fun n ↦ by
    let m : ℕ := max n n₀
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hn₀ (le_max_right n n₀))
    have hpos_card : 0 < vCard S R L m := lt_of_lt_of_le (mul_pos hc₁ (pow_pos hm_pos k))
      (hbd (m : ℝ) (Nat.cast_le.mpr (le_max_right n n₀))).1
    rw [vCard_def, Nat.cast_pos] at hpos_card
    exact (Set.finite_of_ncard_pos hpos_card).subset
      (vSet_mono S R L (Nat.cast_le.mpr (le_max_left n n₀)))
  have hfinT : ∀ n : ℕ, (vSet T R L n).Finite := vSet_finite_of_generating hS R L hfinS
  have hqe_ST := vCard_quasiEquiv_of_generating hS hT R L hfinS
  have hpow_mono : MonotoneOn (fun r : ℝ ↦ r ^ k) (Set.Ici 0) :=
    fun _ hx _ _ hxy ↦ pow_le_pow_left₀ hx hxy k
  have hqe_Spow : QuasiEquiv (vCard S R L) (fun r ↦ r ^ k) :=
    quasiEquiv_of_bigTheta (fun r _ ↦ vCard_nonneg S R L r) (fun r hr ↦ pow_nonneg hr k)
      (monotoneOn_vCard S R L hfinS) hpow_mono hθ
  have hqe_Tpow : QuasiEquiv (vCard T R L) (fun r ↦ r ^ k) :=
    hqe_ST.symm.trans hqe_Spow (monotoneOn_vCard T R L hfinT) hpow_mono
  obtain ⟨K, _, hsub⟩ := exists_symmUnit_pow_subset_of_generating (S := T) (T := S) hT
  have hpos_Sn0 : 0 < vCard S R L n₀ :=
    lt_of_lt_of_le (mul_pos hc₁ (pow_pos (Nat.cast_pos.mpr hn₀) k)) (hbd (n₀ : ℝ) le_rfl).1
  have hsub_n0 : vSet S R L (n₀ : ℝ) ⊆ vSet T R L (K * n₀ : ℕ) :=
    fun x ⟨hxR, y, hyL, hyB⟩ ↦ ⟨hxR, y, hyL, by
      simpa only [← Nat.cast_mul, Nat.floor_natCast] using hsub (n₀ : ℝ) hyB⟩
  have hle_T : vCard S R L n₀ ≤ vCard T R L (K * n₀ : ℕ) := by
    rw [vCard_def, vCard_def]; exact Nat.cast_le.mpr (Set.ncard_le_ncard hsub_n0 (hfinT (K * n₀)))
  exact bigTheta_pow_of_quasiEquiv (monotoneOn_vCard T R L hfinT) k
    (Or.inr ⟨(K * n₀ : ℕ), Nat.cast_nonneg _, lt_of_lt_of_le hpos_Sn0 hle_T⟩) hqe_Tpow

private lemma vSet_univ_singleton_eq (S : Finset G) (r : ℝ) :
    vSet S Set.univ (fun x ↦ {x}) r = Group.symmUnit (S : Set G) ^ ⌊r⌋₊ := by
  ext x; simp only [mem_vSet_iff, Set.mem_univ, true_and, Set.singleton_inter_nonempty]

private lemma vCard_univ_singleton_eq (S : Finset G) :
    vCard S Set.univ (fun x ↦ {x}) = wordGrowthFn S := by
  funext r
  rw [vCard_def, wordGrowthFn_def, Group.wordGrowth_def, vSet_univ_singleton_eq,
    Nat.card_coe_set_eq]

/-- Word growth `wordGrowthFn S` and `wordGrowthFn T` are quasi-equivalent for any two finite
generating sets `S, T` of `G`. -/
theorem wordGrowthFn_quasiEquiv {S T : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (hT : Subgroup.closure (T : Set G) = ⊤) :
    QuasiEquiv (wordGrowthFn S) (wordGrowthFn T) := by
  rw [← vCard_univ_singleton_eq S, ← vCard_univ_singleton_eq T]
  refine vCard_quasiEquiv_of_generating hS hT Set.univ (fun x ↦ {x}) fun n ↦ ?_
  rw [vSet_univ_singleton_eq, Nat.floor_natCast]; exact finite_symmUnit_pow S n

/-- Independence of generating set for polynomial `BigTheta`-growth of `wordGrowthFn`. -/
theorem wordGrowthFn_bigTheta_pow_of_generating {S T : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (hT : Subgroup.closure (T : Set G) = ⊤)
    (l : ℕ) (hθ : BigTheta (wordGrowthFn S) (fun r ↦ r ^ l)) :
    BigTheta (wordGrowthFn T) (fun r ↦ r ^ l) := by
  rw [← vCard_univ_singleton_eq S] at hθ; rw [← vCard_univ_singleton_eq T]
  exact vCard_bigTheta_pow_of_generating hS hT Set.univ (fun x ↦ {x}) l hθ

private noncomputable def twistedConjRep (φ : G →* G)
    (q : MonoidHom.TwistedConjClasses φ) : G :=
  Classical.choose (MonoidHom.TwistedConjClasses.mk_surjective φ q)

private lemma mk_twistedConjRep (φ : G →* G) (q : MonoidHom.TwistedConjClasses φ) :
    MonoidHom.TwistedConjClasses.mk φ (twistedConjRep φ q) = q :=
  Classical.choose_spec (MonoidHom.TwistedConjClasses.mk_surjective φ q)

private lemma twistedConjRep_injective (φ : G →* G) : Function.Injective (twistedConjRep φ) := by
  intro q₁ q₂ h
  simpa only [mk_twistedConjRep] using congrArg (MonoidHom.TwistedConjClasses.mk φ) h

private lemma vSet_twistedConj_eq (φ : G →* G) (S : Finset G) (r : ℝ) :
    vSet S (Set.range (twistedConjRep φ))
        (fun x ↦ {y : G | MonoidHom.IsTwistedConj φ x y}) r =
      twistedConjRep φ ''
        (MonoidHom.TwistedConjClasses.mk φ '' (Group.symmUnit (S : Set G) ^ ⌊r⌋₊)) := by
  ext x
  simp only [mem_vSet_iff, Set.mem_range, Set.mem_image, Set.Nonempty, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨q, hq⟩, y, hy_conj, hy_B⟩ ↦ ⟨q, ⟨y, hy_B, ?_⟩, hq⟩,
    fun ⟨q, ⟨y, hy_B, hqy⟩, hq⟩ ↦ ⟨⟨q, hq⟩, y, ?_, hy_B⟩⟩
  · rw [← hq] at hy_conj
    rw [← mk_twistedConjRep φ q, MonoidHom.TwistedConjClasses.mk_eq_mk_iff]
    exact hy_conj.symm
  · rw [← hq, ← MonoidHom.TwistedConjClasses.mk_eq_mk_iff, mk_twistedConjRep]
    exact hqy.symm

private lemma vCard_twistedConj_eq (φ : G →* G) (S : Finset G) :
    vCard S (Set.range (twistedConjRep φ))
        (fun x ↦ {y : G | MonoidHom.IsTwistedConj φ x y}) = twistedConjGrowthFn φ S := by
  funext r
  rw [vCard_def, twistedConjGrowthFn_def, twistedConjGrowthNat_def, vSet_twistedConj_eq,
    Set.ncard_image_of_injective _ (twistedConjRep_injective φ)]

/-- Twisted conjugacy growth `twistedConjGrowthFn φ S` and `twistedConjGrowthFn φ T` are
quasi-equivalent for any two finite generating sets `S, T` of `G`. -/
theorem twistedConjGrowthFn_quasiEquiv (φ : G →* G) {S T : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (hT : Subgroup.closure (T : Set G) = ⊤) :
    QuasiEquiv (twistedConjGrowthFn φ S) (twistedConjGrowthFn φ T) := by
  rw [← vCard_twistedConj_eq φ S, ← vCard_twistedConj_eq φ T]
  refine vCard_quasiEquiv_of_generating hS hT (Set.range (twistedConjRep φ))
    (fun x ↦ {y : G | MonoidHom.IsTwistedConj φ x y}) fun n ↦ ?_
  rw [vSet_twistedConj_eq, Nat.floor_natCast]; exact ((finite_symmUnit_pow S n).image _).image _

/-- Independence of generating set for polynomial `BigTheta`-growth of `twistedConjGrowthFn`. -/
theorem twistedConjGrowthFn_bigTheta_pow_of_generating (φ : G →* G) {S T : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (hT : Subgroup.closure (T : Set G) = ⊤)
    (k : ℕ) (hθ : BigTheta (twistedConjGrowthFn φ S) (fun r ↦ r ^ k)) :
    BigTheta (twistedConjGrowthFn φ T) (fun r ↦ r ^ k) := by
  rw [← vCard_twistedConj_eq φ S] at hθ; rw [← vCard_twistedConj_eq φ T]
  exact vCard_bigTheta_pow_of_generating hS hT (Set.range (twistedConjRep φ))
    (fun x ↦ {y : G | MonoidHom.IsTwistedConj φ x y}) k hθ

private lemma tendsto_log_div_log_id_of_bigTheta_pow {f : ℝ → ℝ} {k : ℕ}
    (hf : BigTheta f (fun r ↦ r ^ k)) :
    Tendsto (fun r : ℝ ↦ Real.log (f r) / Real.log r) atTop (𝓝 (k : ℝ)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, n₀, _, hbd⟩ := hf
  have hlo_tend : Tendsto (fun r : ℝ ↦ Real.log c₁ / Real.log r + (k : ℝ)) atTop (𝓝 (k : ℝ)) := by
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
  have hhi_tend : Tendsto (fun r : ℝ ↦ Real.log c₂ / Real.log r + (k : ℝ)) atTop (𝓝 (k : ℝ)) := by
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend ?_ ?_
  · filter_upwards [eventually_ge_atTop (max (n₀ : ℝ) 2)] with r hr
    have hlogr_pos : 0 < Real.log r := Real.log_pos (by linarith [le_max_right (n₀ : ℝ) 2])
    have hpow_pos : 0 < r ^ k := pow_pos (by linarith [le_max_right (n₀ : ℝ) 2]) k
    have hlog_le : Real.log (c₁ * r ^ k) ≤ Real.log (f r) :=
      Real.log_le_log (mul_pos hc₁ hpow_pos) (hbd r (le_trans (le_max_left _ _) hr)).1
    rw [Real.log_mul hc₁.ne' hpow_pos.ne', Real.log_pow] at hlog_le
    calc Real.log c₁ / Real.log r + (k : ℝ)
        = (Real.log c₁ + (k : ℝ) * Real.log r) / Real.log r := by field_simp [hlogr_pos.ne']
      _ ≤ Real.log (f r) / Real.log r := div_le_div_of_nonneg_right hlog_le hlogr_pos.le
  · filter_upwards [eventually_ge_atTop (max (n₀ : ℝ) 2)] with r hr
    have hlogr_pos : 0 < Real.log r := Real.log_pos (by linarith [le_max_right (n₀ : ℝ) 2])
    have hpow_pos : 0 < r ^ k := pow_pos (by linarith [le_max_right (n₀ : ℝ) 2]) k
    have hrn₀ := le_trans (le_max_left (n₀ : ℝ) 2) hr
    have hf_pos : 0 < f r := lt_of_lt_of_le (mul_pos hc₁ hpow_pos) (hbd r hrn₀).1
    have hlog_le : Real.log (f r) ≤ Real.log (c₂ * r ^ k) := Real.log_le_log hf_pos (hbd r hrn₀).2
    rw [Real.log_mul hc₂.ne' hpow_pos.ne', Real.log_pow] at hlog_le
    calc Real.log (f r) / Real.log r
        ≤ (Real.log c₂ + (k : ℝ) * Real.log r) / Real.log r :=
          div_le_div_of_nonneg_right hlog_le hlogr_pos.le
      _ = Real.log c₂ / Real.log r + (k : ℝ) := by field_simp [hlogr_pos.ne']

/-- If `f` grows as `Θ(r ^ k)` and `g` grows as `Θ(r ^ l)` with `l > 0`, then
`Real.log (f r) / Real.log (g r)` converges to `k / l`. -/
theorem tendsto_log_div_log_of_bigTheta_pow {f g : ℝ → ℝ} {k l : ℕ} (hl : 0 < l)
    (hf : BigTheta f (fun r ↦ r ^ k)) (hg : BigTheta g (fun r ↦ r ^ l)) :
    Tendsto (fun r : ℝ ↦ Real.log (f r) / Real.log (g r)) atTop (𝓝 ((k : ℝ) / (l : ℝ))) := by
  have hdiv := (tendsto_log_div_log_id_of_bigTheta_pow hf).div
    (tendsto_log_div_log_id_of_bigTheta_pow hg) (Nat.cast_ne_zero.mpr hl.ne')
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (Real.log_pos hr).ne']

/-- If `twistedConjGrowthFn φ S` is `Θ(r ^ k)` and `wordGrowthFn S` is `Θ(r ^ l)` with `0 < l`,
then `HasTwistedConjGrowth φ S ((k : ℝ) / (l : ℝ))`. -/
theorem hasTwistedConjGrowth_of_bigTheta (φ : G →* G) (S : Finset G) {k l : ℕ} (hl : 0 < l)
    (hf : BigTheta (twistedConjGrowthFn φ S) (fun r ↦ r ^ k))
    (hB : BigTheta (wordGrowthFn S) (fun r ↦ r ^ l)) :
    HasTwistedConjGrowth φ S ((k : ℝ) / (l : ℝ)) :=
  hasTwistedConjGrowth_iff.mpr (tendsto_log_div_log_of_bigTheta_pow hl hf hB)

/-- If `f_R^S(r) = Θ(r ^ k)` and `β_G^S(r) = Θ(r ^ l)` with `l > 0` for one finite generating
set `S` of `G`, then for any other finite generating set `T` of `G`, `f_R^T(r) = Θ(r ^ k)`,
`β_G^T(r) = Θ(r ^ l)`, and the twisted conjugacy growth with respect to `T` equals `k / l`. -/
theorem twistedConjGrowth_independent_of_generating (φ : G →* G) {S T : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (hT : Subgroup.closure (T : Set G) = ⊤)
    {k l : ℕ} (hl : 0 < l)
    (hf : BigTheta (twistedConjGrowthFn φ S) (fun r ↦ r ^ k))
    (hB : BigTheta (wordGrowthFn S) (fun r ↦ r ^ l)) :
    BigTheta (twistedConjGrowthFn φ T) (fun r ↦ r ^ k) ∧
      BigTheta (wordGrowthFn T) (fun r ↦ r ^ l) ∧
      HasTwistedConjGrowth φ T ((k : ℝ) / (l : ℝ)) := by
  have hfT := twistedConjGrowthFn_bigTheta_pow_of_generating φ hS hT k hf
  have hBT := wordGrowthFn_bigTheta_pow_of_generating hS hT l hB
  exact ⟨hfT, hBT, hasTwistedConjGrowth_of_bigTheta φ T hl hfT hBT⟩

end GeneratingSetIndependence

end Papers.arxiv_2401_05046

end
