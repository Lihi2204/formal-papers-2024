module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Yixin Tao, László A. Végh,
   "Approximating Competitive Equilibrium by Nash Welfare", arXiv:2402.09994 (v3),
   https://arxiv.org/abs/2402.09994v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Utility Functions, Demand Correspondences, and Gale Substitutes (`arxiv-2402.09994`, Section 2)

Foundational definitions and preliminary lemmas for nonnegative orthants, supergradients and
subgradients, concave continuous monotone utility functions, satiability, Marshallian and Gale
demand correspondences, effective Gale price domains, and Gale-substitutes /
$\Sigma$-Gale-substitutes utility classes.

## Main declarations

- **Orthant and gradients**: `nonnegOrthant`, `supergradOn`, `subgradOn`, `dotProductBilin`,
  `orthantSupergrad`, `orthantSubgrad`, `subgradOn_univ_eq_subdifferential`,
  `subgradOn_eq_subdifferential`, `supergradOn_eq_neg_preimage_subdifferential`,
  `orthantSubgrad_eq_subdifferential`, `supergradOn_antitone`, `le_of_supergradOn_lt`,
  `le_of_lt_supergradOn`.
- **Utilities and satiability**: `IsUtilityFun`, `IsUtilityFun.nonneg`,
  `IsUtilityFun.smul_le_of_le_one`, `IsUtilityFun.le_smul_of_one_le`,
  `IsUtilityFun.pos_of_pos_smul`, `IsUtilityFun.pos_of_smul_pos`,
  `IsUtilityFun.dotProduct_le_of_mem_orthantSupergrad`, `IsNonSatiable`, `IsSatiable`,
  `not_isNonSatiable_iff_isSatiable`.
- **Demand and Gale demand**: `demandSet`, `IsNonSatiable.dotProduct_eq_of_mem_demandSet`,
  `HasSequentialDemandAttainmentPos`, `HasSequentialDemandAttainment`,
  `HasSequentialDemandAttainment.to_pos`, `galeObj`, `galeDemandSet`, `galePriceDomain`,
  `galeDualTerm`, `galeObj_eq_of_mem_galeDemandSet`.
- **Gale-substitutes classes**: `IsGaleSubstitutes`, `IsSigmaGaleSubstitutes`,
  `not_zero_mem_galePriceDomain_of_isNonSatiable`, `zero_mem_galePriceDomain_iff_isSatiable`,
  `isSigmaGaleSubstitutes_iff_isGaleSubstitutes_of_isNonSatiable`.

## Source correspondence

- `setting.tex`, Section `\label{sec:prelim}`: lines 4--10
  (`nonnegOrthant`, `supergradOn`, `subgradOn`, `orthantSupergrad`, `orthantSubgrad`);
  lines 14--21 (`\label{def:utility-function}`, `IsUtilityFun`, `IsNonSatiable`, `IsSatiable`);
  lines 28--35 (`\eqref{def:demand}`, `demandSet`,
  `dotProduct_eq_of_mem_demandSet`, `HasSequentialDemandAttainmentPos`,
  `HasSequentialDemandAttainment`); lines 39--53 (`\eqref{def:galedemand}`, `\eqref{def:FQ}`,
  `galeObj`, `galeDemandSet`, `galePriceDomain`, `galeDualTerm`); lines 51--53, 202--213
  (`\label{def:gale-subs}`, `\eqref{prop:satiate}`, `IsGaleSubstitutes`,
  `IsSigmaGaleSubstitutes`, `not_zero_mem_galePriceDomain_of_isNonSatiable`,
  `zero_mem_galePriceDomain_iff_isSatiable`,
  `isSigmaGaleSubstitutes_iff_isGaleSubstitutes_of_isNonSatiable`).
- `SPLC_Gale_substitutes.tex`, Lemma `\label{lem:univariate}`
  (lines 5--7): `supergradOn_antitone`, `le_of_supergradOn_lt`, `le_of_lt_supergradOn`.

## Formalization notes

- `setting.tex` (`arXiv:2402.09994v3`, lines 33--35, 51--52): Assumption 1 is stated only for
  $b > 0$ (`HasSequentialDemandAttainmentPos`), whereas line 52 claims $\mathbf{0} \in
  \mathrm{pdom}(u)$ iff $u$ is satiable. Extending Assumption 1 to $b \ge 0$
  (`HasSequentialDemandAttainment`) restores `zero_mem_galePriceDomain_iff_isSatiable` and
  `not_zero_mem_galePriceDomain_of_isNonSatiable`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2402_09994

/-! ### Nonnegative orthant, supergradients, and subgradients -/

section Orthant

/-- The nonnegative orthant `{x : M → ℝ | ∀ j, 0 ≤ x j}`. -/
def nonnegOrthant (M : Type*) : Set (M → ℝ) := {x | ∀ j, 0 ≤ x j}

theorem nonnegOrthant_def (M : Type*) : nonnegOrthant M = {x | ∀ j, 0 ≤ x j} := rfl

@[simp, grind =]
theorem mem_nonnegOrthant_iff {M : Type*} {x : M → ℝ} :
    x ∈ nonnegOrthant M ↔ ∀ j, 0 ≤ x j := Iff.rfl

/-- The nonnegative orthant is convex. -/
theorem convex_nonnegOrthant (M : Type*) : Convex ℝ (nonnegOrthant M) :=
  fun _ hx _ hy _ _ ha hb _ j => add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

/-- Zero belongs to the nonnegative orthant. -/
theorem zero_mem_nonnegOrthant (M : Type*) : (0 : M → ℝ) ∈ nonnegOrthant M := fun _ => le_rfl

/-- Sum of two vectors in the nonnegative orthant lies in the nonnegative orthant. -/
theorem add_mem_nonnegOrthant {M : Type*} {x y : M → ℝ}
    (hx : x ∈ nonnegOrthant M) (hy : y ∈ nonnegOrthant M) : x + y ∈ nonnegOrthant M :=
  fun j => add_nonneg (hx j) (hy j)

/-- Nonnegative scalar multiple of a vector in the nonnegative orthant lies in it. -/
theorem smul_mem_nonnegOrthant {M : Type*} {c : ℝ} {x : M → ℝ}
    (hc : 0 ≤ c) (hx : x ∈ nonnegOrthant M) : c • x ∈ nonnegOrthant M :=
  fun j => mul_nonneg hc (hx j)

end Orthant

section SuperSubgrad

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Supergradients of `f : E → ℝ` at `x` on domain `D` with respect to bilinear pairing `B`. -/
def supergradOn (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (D : Set E) (f : E → ℝ) (x : E) : Set E :=
  {g | x ∈ D ∧ ∀ y ∈ D, f y ≤ f x + B g (y - x)}

theorem supergradOn_def (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (D : Set E) (f : E → ℝ) (x : E) :
    supergradOn B D f x = {g | x ∈ D ∧ ∀ y ∈ D, f y ≤ f x + B g (y - x)} := rfl

@[simp, grind =]
theorem mem_supergradOn_iff {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {D : Set E} {f : E → ℝ} {x g : E} :
    g ∈ supergradOn B D f x ↔ x ∈ D ∧ ∀ y ∈ D, f y ≤ f x + B g (y - x) := Iff.rfl

/-- Subgradients of `f : E → ℝ` at `x` on domain `D` with respect to bilinear pairing `B`. -/
def subgradOn (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (D : Set E) (f : E → ℝ) (x : E) : Set E :=
  {g | x ∈ D ∧ ∀ y ∈ D, f x + B g (y - x) ≤ f y}

theorem subgradOn_def (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (D : Set E) (f : E → ℝ) (x : E) :
    subgradOn B D f x = {g | x ∈ D ∧ ∀ y ∈ D, f x + B g (y - x) ≤ f y} := rfl

@[simp, grind =]
theorem mem_subgradOn_iff {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {D : Set E} {f : E → ℝ} {x g : E} :
    g ∈ subgradOn B D f x ↔ x ∈ D ∧ ∀ y ∈ D, f x + B g (y - x) ≤ f y := Iff.rfl

/-- Negating a supergradient of `f` yields a subgradient of `-f`. -/
theorem neg_mem_subgradOn_neg_iff {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {D : Set E} {f : E → ℝ} {x g : E} :
    -g ∈ subgradOn B D (-f) x ↔ g ∈ supergradOn B D f x := by
  simp only [mem_subgradOn_iff, mem_supergradOn_iff, Pi.neg_apply, map_neg, LinearMap.neg_apply]
  refine and_congr_right fun _ => forall₂_congr fun y _ => ?_
  constructor <;> intro h <;> linarith

/-- Bridge between global `subgradOn` and `TauCeti.subdifferential`. -/
theorem subgradOn_univ_eq_subdifferential (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (f : E → ℝ) (x : E) :
    subgradOn B Set.univ f x = TauCeti.subdifferential B.flip (fun z => (f z : EReal)) x := by
  ext g; rw [TauCeti.mem_subdifferential_coe_iff]; simp

/-- Bridge between domain-restricted `subgradOn` and `TauCeti.subdifferential` of the `⊤`-extended
indicator function. -/
theorem subgradOn_eq_subdifferential (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (D : Set E)
    [DecidablePred (· ∈ D)] (f : E → ℝ) (x : E) :
    subgradOn B D f x =
      TauCeti.subdifferential B.flip (fun z => if z ∈ D then (f z : EReal) else ⊤) x := by
  ext g
  by_cases hx : x ∈ D
  · rw [TauCeti.mem_subdifferential_ite_iff B.flip hx]; simp [hx]
  · have htop : (if x ∈ D then (f x : EReal) else ⊤) = ⊤ := by simp [hx]
    rw [TauCeti.subdifferential_eq_empty_of_eq_top B.flip htop]; simp [hx]

/-- Bridge between `supergradOn` and `TauCeti.subdifferential` via negation. -/
theorem supergradOn_eq_neg_preimage_subdifferential (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (D : Set E)
    [DecidablePred (· ∈ D)] (f : E → ℝ) (x : E) :
    supergradOn B D f x =
      (fun g => -g) ⁻¹'
        TauCeti.subdifferential B.flip (fun z => if z ∈ D then (-f z : EReal) else ⊤) x := by
  ext g
  rw [Set.mem_preimage, ← neg_mem_subgradOn_neg_iff, subgradOn_eq_subdifferential B D (-f) x]
  rfl

end SuperSubgrad

section OrthantGrad

/-- Standard dot-product bilinear pairing on `M → ℝ`. -/
def dotProductBilin (M : Type*) [Fintype M] : (M → ℝ) →ₗ[ℝ] (M → ℝ) →ₗ[ℝ] ℝ where
  toFun g :=
    { toFun := fun y => g ⬝ᵥ y
      map_add' := dotProduct_add g
      map_smul' := fun c y => by simp [dotProduct_smul] }
  map_add' _ _ := by ext y; simp [add_dotProduct]
  map_smul' _ _ := by ext y; simp [smul_dotProduct]

@[simp]
theorem dotProductBilin_apply {M : Type*} [Fintype M] (g y : M → ℝ) :
    dotProductBilin M g y = g ⬝ᵥ y := rfl

/-- Supergradients of `u : (M → ℝ) → ℝ` at `x` on the nonnegative orthant. -/
def orthantSupergrad {M : Type*} [Fintype M] (u : (M → ℝ) → ℝ) (x : M → ℝ) : Set (M → ℝ) :=
  {g | x ∈ nonnegOrthant M ∧ ∀ y ∈ nonnegOrthant M, u y ≤ u x + g ⬝ᵥ (y - x)}

theorem orthantSupergrad_def {M : Type*} [Fintype M] (u : (M → ℝ) → ℝ) (x : M → ℝ) :
    orthantSupergrad u x =
      {g | x ∈ nonnegOrthant M ∧ ∀ y ∈ nonnegOrthant M, u y ≤ u x + g ⬝ᵥ (y - x)} := rfl

@[simp, grind =]
theorem mem_orthantSupergrad_iff {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ} {x g : M → ℝ} :
    g ∈ orthantSupergrad u x ↔
      x ∈ nonnegOrthant M ∧ ∀ y ∈ nonnegOrthant M, u y ≤ u x + g ⬝ᵥ (y - x) := Iff.rfl

/-- Subgradients of `u : (M → ℝ) → ℝ` at `x` on the nonnegative orthant. -/
def orthantSubgrad {M : Type*} [Fintype M] (u : (M → ℝ) → ℝ) (x : M → ℝ) : Set (M → ℝ) :=
  {g | x ∈ nonnegOrthant M ∧ ∀ y ∈ nonnegOrthant M, u x + g ⬝ᵥ (y - x) ≤ u y}

theorem orthantSubgrad_def {M : Type*} [Fintype M] (u : (M → ℝ) → ℝ) (x : M → ℝ) :
    orthantSubgrad u x =
      {g | x ∈ nonnegOrthant M ∧ ∀ y ∈ nonnegOrthant M, u x + g ⬝ᵥ (y - x) ≤ u y} := rfl

@[simp, grind =]
theorem mem_orthantSubgrad_iff {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ} {x g : M → ℝ} :
    g ∈ orthantSubgrad u x ↔
      x ∈ nonnegOrthant M ∧ ∀ y ∈ nonnegOrthant M, u x + g ⬝ᵥ (y - x) ≤ u y := Iff.rfl

/-- Negating an orthant supergradient of `u` yields an orthant subgradient of `-u`. -/
theorem neg_mem_orthantSubgrad_neg_iff {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ} {x g : M → ℝ} :
    -g ∈ orthantSubgrad (-u) x ↔ g ∈ orthantSupergrad u x := by
  simp only [mem_orthantSubgrad_iff, mem_orthantSupergrad_iff, Pi.neg_apply, neg_dotProduct]
  refine and_congr_right fun _ => forall₂_congr fun y _ => ?_
  constructor <;> intro h <;> linarith

theorem orthantSupergrad_eq_supergradOn {M : Type*} [Fintype M] (u : (M → ℝ) → ℝ) (x : M → ℝ) :
    orthantSupergrad u x = supergradOn (dotProductBilin M) (nonnegOrthant M) u x := rfl

theorem orthantSubgrad_eq_subgradOn {M : Type*} [Fintype M] (u : (M → ℝ) → ℝ) (x : M → ℝ) :
    orthantSubgrad u x = subgradOn (dotProductBilin M) (nonnegOrthant M) u x := rfl

/-- Bridge from `orthantSubgrad` to `TauCeti.subdifferential`. -/
theorem orthantSubgrad_eq_subdifferential {M : Type*} [Fintype M] (u : (M → ℝ) → ℝ) (x : M → ℝ)
    [DecidablePred (· ∈ nonnegOrthant M)] :
    orthantSubgrad u x =
      TauCeti.subdifferential (dotProductBilin M).flip
        (fun z => if z ∈ nonnegOrthant M then (u z : EReal) else ⊤) x :=
  subgradOn_eq_subdifferential (dotProductBilin M) (nonnegOrthant M) u x

end OrthantGrad

section UnivariateSupergrad

/-- Characterization of supergradients on `[0, ∞)`. -/
theorem mem_supergradOn_Ici_iff {v : ℝ → ℝ} {a g : ℝ} :
    g ∈ supergradOn (LinearMap.mul ℝ ℝ) (Set.Ici (0 : ℝ)) v a ↔
      0 ≤ a ∧ ∀ y : ℝ, 0 ≤ y → v y ≤ v a + g * (y - a) := Iff.rfl

/-- Monotonicity of univariate supergradients: if `g` is a supergradient of `v` at `a` on `D`,
`g'` is a supergradient at `a'` on `D`, and `a < a'`, then `g' ≤ g`. -/
theorem supergradOn_antitone {D : Set ℝ} {v : ℝ → ℝ} {a a' g g' : ℝ}
    (hg : g ∈ supergradOn (LinearMap.mul ℝ ℝ) D v a)
    (hg' : g' ∈ supergradOn (LinearMap.mul ℝ ℝ) D v a') (haa' : a < a') : g' ≤ g := by
  have h1 : v a' ≤ v a + g * (a' - a) := hg.2 a' hg'.1
  have h2 : v a ≤ v a' + g' * (a - a') := hg'.2 a hg.1
  nlinarith

/-- Contrapositive of univariate supergradient monotonicity: if `g` is a supergradient at `a`,
`g'` is a supergradient at `a'`, and `g' < g`, then `a ≤ a'`. -/
theorem le_of_supergradOn_lt {D : Set ℝ} {v : ℝ → ℝ} {a a' g g' : ℝ}
    (hg : g ∈ supergradOn (LinearMap.mul ℝ ℝ) D v a)
    (hg' : g' ∈ supergradOn (LinearMap.mul ℝ ℝ) D v a') (hgg' : g' < g) : a ≤ a' := by
  by_contra hlt
  exact absurd (supergradOn_antitone hg' hg (lt_of_not_ge hlt)) (not_le_of_gt hgg')

/-- Swapped-argument contrapositive of univariate supergradient monotonicity: if `g` is a
supergradient at `a`, `g'` is a supergradient at `a'`, and `g < g'`, then `a' ≤ a`. -/
theorem le_of_lt_supergradOn {D : Set ℝ} {v : ℝ → ℝ} {a a' g g' : ℝ}
    (hg : g ∈ supergradOn (LinearMap.mul ℝ ℝ) D v a)
    (hg' : g' ∈ supergradOn (LinearMap.mul ℝ ℝ) D v a') (hgg' : g < g') : a' ≤ a :=
  le_of_supergradOn_lt hg' hg hgg'

end UnivariateSupergrad

/-! ### Utility functions and satiability -/

section Utility

/-- A utility function on `M → ℝ` is zero at the origin, concave, continuous, and monotone
non-decreasing on the nonnegative orthant, and strictly positive at some nonnegative bundle. -/
class IsUtilityFun {M : Type*} [Fintype M] (u : (M → ℝ) → ℝ) : Prop where
  /-- Utility at the zero bundle is zero. -/
  map_zero : u 0 = 0
  /-- Utility is concave on the nonnegative orthant. -/
  concaveOn : ConcaveOn ℝ (nonnegOrthant M) u
  /-- Utility is continuous on the nonnegative orthant. -/
  continuousOn : ContinuousOn u (nonnegOrthant M)
  /-- Utility is monotone non-decreasing on the nonnegative orthant. -/
  monotoneOn : MonotoneOn u (nonnegOrthant M)
  /-- There exists a nonnegative bundle with strictly positive utility. -/
  exists_pos : ∃ x ∈ nonnegOrthant M, 0 < u x

/-- Utility is nonnegative on the nonnegative orthant. -/
theorem IsUtilityFun.nonneg {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ} [hu : IsUtilityFun u]
    {x : M → ℝ} (hx : x ∈ nonnegOrthant M) : 0 ≤ u x := by
  have h0 := hu.monotoneOn (zero_mem_nonnegOrthant M) hx hx; rwa [hu.map_zero] at h0

/-- Concavity and `u 0 = 0` give super-homogeneity `t * u x ≤ u (t • x)` for `0 ≤ t ≤ 1`. -/
theorem IsUtilityFun.smul_le_of_le_one {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ}
    [hu : IsUtilityFun u] {x : M → ℝ} (hx : x ∈ nonnegOrthant M)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t * u x ≤ u (t • x) := by
  have hc := hu.concaveOn.2 hx (zero_mem_nonnegOrthant M) ht0 (sub_nonneg.mpr ht1)
    (add_sub_cancel t 1)
  simpa [hu.map_zero, smul_eq_mul] using hc

/-- Concavity and `u 0 = 0` give sub-homogeneity `u (t • x) ≤ t * u x` for `1 ≤ t`. -/
theorem IsUtilityFun.le_smul_of_one_le {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ}
    [hu : IsUtilityFun u] {x : M → ℝ} (hx : x ∈ nonnegOrthant M) {t : ℝ} (ht : 1 ≤ t) :
    u (t • x) ≤ t * u x := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hsmul := hu.smul_le_of_le_one (smul_mem_nonnegOrthant ht_pos.le hx)
    (inv_nonneg.mpr ht_pos.le) (inv_le_one_of_one_le₀ ht)
  rw [inv_smul_smul₀ ht_pos.ne'] at hsmul
  have hmul := mul_le_mul_of_nonneg_left hsmul ht_pos.le
  rwa [mul_inv_cancel_left₀ ht_pos.ne'] at hmul

/-- Positive scalar multiples of strictly positive-utility bundles retain positive utility. -/
theorem IsUtilityFun.pos_of_pos_smul {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ}
    [hu : IsUtilityFun u] {x : M → ℝ} (hx : x ∈ nonnegOrthant M) {t : ℝ} (ht : 0 < t)
    (hux : 0 < u x) : 0 < u (t • x) := by
  rcases le_total t 1 with ht1 | ht1
  · exact lt_of_lt_of_le (mul_pos ht hux) (hu.smul_le_of_le_one hx ht.le ht1)
  · have hle : x ≤ t • x := fun j => by simpa using mul_le_mul_of_nonneg_right ht1 (hx j)
    exact lt_of_lt_of_le hux (hu.monotoneOn hx (smul_mem_nonnegOrthant ht.le hx) hle)

/-- If a nonnegative scalar multiple `t • x` has strictly positive utility, so does `x`. -/
theorem IsUtilityFun.pos_of_smul_pos {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ}
    [hu : IsUtilityFun u] {x : M → ℝ} (hx : x ∈ nonnegOrthant M) {t : ℝ} (ht : 0 ≤ t)
    (hutx : 0 < u (t • x)) : 0 < u x := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hu.map_zero] at hutx
  · rcases le_total t 1 with ht1 | ht1
    · have hle : t • x ≤ x := fun j => by simpa using mul_le_mul_of_nonneg_right ht1 (hx j)
      exact lt_of_lt_of_le hutx (hu.monotoneOn (smul_mem_nonnegOrthant ht_pos.le hx) hx hle)
    · exact (mul_pos_iff_of_pos_left ht_pos).mp
        (lt_of_lt_of_le hutx (hu.le_smul_of_one_le hx ht1))

/-- For any orthant supergradient `g` of `u` at `x`, `g ⬝ᵥ x ≤ u x`. -/
theorem IsUtilityFun.dotProduct_le_of_mem_orthantSupergrad {M : Type*} [Fintype M]
    {u : (M → ℝ) → ℝ} [hu : IsUtilityFun u] {x g : M → ℝ} (hg : g ∈ orthantSupergrad u x) :
    g ⬝ᵥ x ≤ u x := by
  have h0 := hg.2 0 (zero_mem_nonnegOrthant M)
  rw [hu.map_zero, zero_sub, dotProduct_neg] at h0; linarith

/-- A utility function `u` is non-satiable if every nonnegative bundle can be strictly improved
by another nonnegative bundle. -/
def IsNonSatiable {M : Type*} (u : (M → ℝ) → ℝ) : Prop :=
  ∀ x ∈ nonnegOrthant M, ∃ y ∈ nonnegOrthant M, u x < u y

theorem isNonSatiable_def {M : Type*} (u : (M → ℝ) → ℝ) :
    IsNonSatiable u = ∀ x ∈ nonnegOrthant M, ∃ y ∈ nonnegOrthant M, u x < u y := rfl

@[simp, grind =]
theorem isNonSatiable_iff {M : Type*} {u : (M → ℝ) → ℝ} :
    IsNonSatiable u ↔ ∀ x ∈ nonnegOrthant M, ∃ y ∈ nonnegOrthant M, u x < u y := Iff.rfl

/-- A utility function `u` is satiable if some nonnegative bundle attains the global maximum
utility over the nonnegative orthant. -/
def IsSatiable {M : Type*} (u : (M → ℝ) → ℝ) : Prop :=
  ∃ x ∈ nonnegOrthant M, ∀ y ∈ nonnegOrthant M, u y ≤ u x

theorem isSatiable_def {M : Type*} (u : (M → ℝ) → ℝ) :
    IsSatiable u = ∃ x ∈ nonnegOrthant M, ∀ y ∈ nonnegOrthant M, u y ≤ u x := rfl

@[simp, grind =]
theorem isSatiable_iff {M : Type*} {u : (M → ℝ) → ℝ} :
    IsSatiable u ↔ ∃ x ∈ nonnegOrthant M, ∀ y ∈ nonnegOrthant M, u y ≤ u x := Iff.rfl

/-- Negation of non-satiability is equivalent to satiability. -/
theorem not_isNonSatiable_iff_isSatiable {M : Type*} (u : (M → ℝ) → ℝ) :
    ¬ IsNonSatiable u ↔ IsSatiable u := by simp [IsNonSatiable, IsSatiable]

end Utility

/-! ### Demand correspondence and sequential demand attainment -/

section Demand

variable {M : Type*} [Fintype M]

/-- The Marshallian demand correspondence at prices `p` and budget `b`. -/
def demandSet (u : (M → ℝ) → ℝ) (p : M → ℝ) (b : ℝ) : Set (M → ℝ) :=
  {x ∈ nonnegOrthant M | p ⬝ᵥ x ≤ b ∧ ∀ y ∈ nonnegOrthant M, p ⬝ᵥ y ≤ b → u y ≤ u x}

theorem demandSet_def (u : (M → ℝ) → ℝ) (p : M → ℝ) (b : ℝ) :
    demandSet u p b =
      {x ∈ nonnegOrthant M | p ⬝ᵥ x ≤ b ∧ ∀ y ∈ nonnegOrthant M, p ⬝ᵥ y ≤ b → u y ≤ u x} := rfl

@[simp, grind =]
theorem mem_demandSet_iff {u : (M → ℝ) → ℝ} {p : M → ℝ} {b : ℝ} {x : M → ℝ} :
    x ∈ demandSet u p b ↔
      x ∈ nonnegOrthant M ∧ p ⬝ᵥ x ≤ b ∧ ∀ y ∈ nonnegOrthant M, p ⬝ᵥ y ≤ b → u y ≤ u x :=
  Iff.rfl

/-- Under a non-satiable utility function, every optimal bundle in the demand correspondence
exhausts the budget `b`. -/
theorem IsNonSatiable.dotProduct_eq_of_mem_demandSet {u : (M → ℝ) → ℝ} [hu_util : IsUtilityFun u]
    (hu : IsNonSatiable u) {p : M → ℝ} {b : ℝ} {x : M → ℝ} (hx : x ∈ demandSet u p b) :
    p ⬝ᵥ x = b := by
  rcases hx with ⟨hx_nn, hx_le, hx_max⟩
  by_contra hne
  have hlt : p ⬝ᵥ x < b := lt_of_le_of_ne hx_le hne
  obtain ⟨y, hy_nn, huy⟩ := hu x hx_nn
  rcases le_or_gt (p ⬝ᵥ y) b with hpy | hpy
  · exact absurd (hx_max y hy_nn hpy) (not_le_of_gt huy)
  · have hden : 0 < p ⬝ᵥ y - p ⬝ᵥ x := sub_pos.mpr (lt_trans hlt hpy)
    set t : ℝ := (b - p ⬝ᵥ x) / (p ⬝ᵥ y - p ⬝ᵥ x)
    have ht0 : 0 < t := div_pos (sub_pos.mpr hlt) hden
    have ht1 : t < 1 := (div_lt_one hden).mpr (sub_lt_sub_right hpy (p ⬝ᵥ x))
    set z : M → ℝ := (1 - t) • x + t • y
    have hz_nn : z ∈ nonnegOrthant M :=
      convex_nonnegOrthant M hx_nn hy_nn (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hz_budget : p ⬝ᵥ z ≤ b := by
      have hdot : p ⬝ᵥ z = (1 - t) * (p ⬝ᵥ x) + t * (p ⬝ᵥ y) := by
        simp only [z, dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [hdot]
      have heq : (1 - t) * (p ⬝ᵥ x) + t * (p ⬝ᵥ y) = b := by
        simp only [t]; field_simp [hden.ne']; ring
      exact heq.le
    have hz_util : u x < u z := by
      have hc := hu_util.concaveOn.2 hx_nn hy_nn (sub_nonneg.mpr ht1.le) ht0.le
        (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hc
      exact lt_of_lt_of_le (by nlinarith) hc
    exact absurd (hx_max z hz_nn hz_budget) (not_le_of_gt hz_util)

/-- Sequential demand attainment for strictly positive budgets `b > 0`: any convergent-cost,
convergent-utility sequence of nonnegative bundles with positive limit budget `b` has a feasible
attainment point. -/
def HasSequentialDemandAttainmentPos (u : (M → ℝ) → ℝ) : Prop :=
  ∀ p ∈ nonnegOrthant M, ∀ b : ℝ, 0 < b → ∀ x : ℕ → M → ℝ, (∀ k, x k ∈ nonnegOrthant M) →
    ∀ val : ℝ, Tendsto (fun k => p ⬝ᵥ x k) atTop (𝓝 b) →
    Tendsto (fun k => u (x k)) atTop (𝓝 val) →
    ∃ xStar ∈ nonnegOrthant M, u xStar = val ∧ p ⬝ᵥ xStar ≤ b

theorem hasSequentialDemandAttainmentPos_def (u : (M → ℝ) → ℝ) :
    HasSequentialDemandAttainmentPos u =
      (∀ p ∈ nonnegOrthant M, ∀ b : ℝ, 0 < b → ∀ x : ℕ → M → ℝ, (∀ k, x k ∈ nonnegOrthant M) →
        ∀ val : ℝ, Tendsto (fun k => p ⬝ᵥ x k) atTop (𝓝 b) →
        Tendsto (fun k => u (x k)) atTop (𝓝 val) →
        ∃ xStar ∈ nonnegOrthant M, u xStar = val ∧ p ⬝ᵥ xStar ≤ b) := rfl

@[simp, grind =]
theorem hasSequentialDemandAttainmentPos_iff {u : (M → ℝ) → ℝ} :
    HasSequentialDemandAttainmentPos u ↔
      ∀ p ∈ nonnegOrthant M, ∀ b : ℝ, 0 < b → ∀ x : ℕ → M → ℝ, (∀ k, x k ∈ nonnegOrthant M) →
        ∀ val : ℝ, Tendsto (fun k => p ⬝ᵥ x k) atTop (𝓝 b) →
        Tendsto (fun k => u (x k)) atTop (𝓝 val) →
        ∃ xStar ∈ nonnegOrthant M, u xStar = val ∧ p ⬝ᵥ xStar ≤ b := Iff.rfl

/-- Extended sequential demand attainment for all nonnegative budgets `b ≥ 0`. -/
def HasSequentialDemandAttainment (u : (M → ℝ) → ℝ) : Prop :=
  ∀ p ∈ nonnegOrthant M, ∀ b : ℝ, 0 ≤ b → ∀ x : ℕ → M → ℝ, (∀ k, x k ∈ nonnegOrthant M) →
    ∀ val : ℝ, Tendsto (fun k => p ⬝ᵥ x k) atTop (𝓝 b) →
    Tendsto (fun k => u (x k)) atTop (𝓝 val) →
    ∃ xStar ∈ nonnegOrthant M, u xStar = val ∧ p ⬝ᵥ xStar ≤ b

theorem hasSequentialDemandAttainment_def (u : (M → ℝ) → ℝ) :
    HasSequentialDemandAttainment u =
      (∀ p ∈ nonnegOrthant M, ∀ b : ℝ, 0 ≤ b → ∀ x : ℕ → M → ℝ, (∀ k, x k ∈ nonnegOrthant M) →
        ∀ val : ℝ, Tendsto (fun k => p ⬝ᵥ x k) atTop (𝓝 b) →
        Tendsto (fun k => u (x k)) atTop (𝓝 val) →
        ∃ xStar ∈ nonnegOrthant M, u xStar = val ∧ p ⬝ᵥ xStar ≤ b) := rfl

@[simp, grind =]
theorem hasSequentialDemandAttainment_iff {u : (M → ℝ) → ℝ} :
    HasSequentialDemandAttainment u ↔
      ∀ p ∈ nonnegOrthant M, ∀ b : ℝ, 0 ≤ b → ∀ x : ℕ → M → ℝ, (∀ k, x k ∈ nonnegOrthant M) →
        ∀ val : ℝ, Tendsto (fun k => p ⬝ᵥ x k) atTop (𝓝 b) →
        Tendsto (fun k => u (x k)) atTop (𝓝 val) →
        ∃ xStar ∈ nonnegOrthant M, u xStar = val ∧ p ⬝ᵥ xStar ≤ b := Iff.rfl

/-- Extended sequential demand attainment implies the positive-budget variant. -/
theorem HasSequentialDemandAttainment.to_pos {u : (M → ℝ) → ℝ}
    (h : HasSequentialDemandAttainment u) : HasSequentialDemandAttainmentPos u :=
  fun p hp b hb => h p hp b hb.le

end Demand

/-! ### Gale demand correspondence and price domain -/

section GaleDemand

variable {M : Type*} [Fintype M]

/-- The Gale objective `b * log (u y) - q ⬝ᵥ y` (evaluated only on bundles with `0 < u y`). -/
noncomputable def galeObj (u : (M → ℝ) → ℝ) (q : M → ℝ) (b : ℝ) (y : M → ℝ) : ℝ :=
  b * Real.log (u y) - q ⬝ᵥ y

theorem galeObj_def (u : (M → ℝ) → ℝ) (q : M → ℝ) (b : ℝ) (y : M → ℝ) :
    galeObj u q b y = b * Real.log (u y) - q ⬝ᵥ y := rfl

/-- The Gale demand correspondence at prices `q` and budget `b`, restricted to bundles with
strictly positive utility `0 < u y` to guard against `Real.log 0 = 0`. -/
def galeDemandSet (u : (M → ℝ) → ℝ) (q : M → ℝ) (b : ℝ) : Set (M → ℝ) :=
  {y ∈ nonnegOrthant M |
    0 < u y ∧ ∀ z ∈ nonnegOrthant M, 0 < u z → galeObj u q b z ≤ galeObj u q b y}

theorem galeDemandSet_def (u : (M → ℝ) → ℝ) (q : M → ℝ) (b : ℝ) :
    galeDemandSet u q b =
      {y ∈ nonnegOrthant M |
        0 < u y ∧ ∀ z ∈ nonnegOrthant M, 0 < u z → galeObj u q b z ≤ galeObj u q b y} := rfl

@[simp, grind =]
theorem mem_galeDemandSet_iff {u : (M → ℝ) → ℝ} {q : M → ℝ} {b : ℝ} {y : M → ℝ} :
    y ∈ galeDemandSet u q b ↔
      y ∈ nonnegOrthant M ∧ 0 < u y ∧
        ∀ z ∈ nonnegOrthant M, 0 < u z → galeObj u q b z ≤ galeObj u q b y := Iff.rfl

/-- The effective price domain `pdom(u)` of nonnegative prices `q` for which the Gale objective
is bounded above over positive-utility bundles for some `b > 0`. -/
def galePriceDomain (u : (M → ℝ) → ℝ) : Set (M → ℝ) :=
  {q ∈ nonnegOrthant M |
    ∃ b > 0, BddAbove ((galeObj u q b) '' {y ∈ nonnegOrthant M | 0 < u y})}

theorem galePriceDomain_def (u : (M → ℝ) → ℝ) :
    galePriceDomain u =
      {q ∈ nonnegOrthant M |
        ∃ b > 0, BddAbove ((galeObj u q b) '' {y ∈ nonnegOrthant M | 0 < u y})} := rfl

@[simp, grind =]
theorem mem_galePriceDomain_iff {u : (M → ℝ) → ℝ} {q : M → ℝ} :
    q ∈ galePriceDomain u ↔
      q ∈ nonnegOrthant M ∧
        ∃ b > 0, BddAbove ((galeObj u q b) '' {y ∈ nonnegOrthant M | 0 < u y}) := Iff.rfl

/-- The per-agent Lagrangian dual term `sSup_{y ≥ 0, u y > 0} (b * log (u y) - q ⬝ᵥ y)`. -/
noncomputable def galeDualTerm (u : (M → ℝ) → ℝ) (q : M → ℝ) (b : ℝ) : ℝ :=
  sSup ((galeObj u q b) '' {y ∈ nonnegOrthant M | 0 < u y})

theorem galeDualTerm_def (u : (M → ℝ) → ℝ) (q : M → ℝ) (b : ℝ) :
    galeDualTerm u q b = sSup ((galeObj u q b) '' {y ∈ nonnegOrthant M | 0 < u y}) := rfl

/-- Any bundle in `galeDemandSet u q b` attains `galeDualTerm u q b`. -/
theorem galeObj_eq_of_mem_galeDemandSet {u : (M → ℝ) → ℝ} {q : M → ℝ} {b : ℝ} {y : M → ℝ}
    (hy : y ∈ galeDemandSet u q b) : galeObj u q b y = galeDualTerm u q b := by
  rcases hy with ⟨hy_nn, hy_pos, hy_max⟩
  set S : Set ℝ := (galeObj u q b) '' {z ∈ nonnegOrthant M | 0 < u z}
  have hy_mem : galeObj u q b y ∈ S := ⟨y, ⟨hy_nn, hy_pos⟩, rfl⟩
  have hbdd : BddAbove S := ⟨galeObj u q b y, by
    rintro r ⟨z, ⟨hz_nn, hz_pos⟩, rfl⟩; exact hy_max z hz_nn hz_pos⟩
  refine le_antisymm (le_csSup hbdd hy_mem) (csSup_le ⟨galeObj u q b y, hy_mem⟩ ?_)
  rintro r ⟨z, ⟨hz_nn, hz_pos⟩, rfl⟩; exact hy_max z hz_nn hz_pos

end GaleDemand

/-! ### Gale-substitutes and $\Sigma$-Gale-substitutes utilities -/

section GaleSubstitutes

variable {M : Type*} [Fintype M]

/-- A utility function `u` is Gale-substitutes if lowering prices `q' ≤ q` in `pdom(u)` allows
selecting a Gale demand bundle `y' ≤ y` on unchanged-price coordinates, and lowering the budget
`0 < b' ≤ b` allows selecting a coordinatewise smaller Gale demand bundle `y' ≤ y`. -/
def IsGaleSubstitutes (u : (M → ℝ) → ℝ) : Prop :=
  (∀ b > 0, ∀ q ∈ galePriceDomain u, ∀ q' ∈ galePriceDomain u, q' ≤ q →
    ∀ y ∈ galeDemandSet u q b, ∃ y' ∈ galeDemandSet u q' b, ∀ j, q' j = q j → y' j ≤ y j) ∧
  (∀ b b' : ℝ, 0 < b' → b' ≤ b → ∀ q ∈ galePriceDomain u,
    ∀ y ∈ galeDemandSet u q b, ∃ y' ∈ galeDemandSet u q b', y' ≤ y)

theorem isGaleSubstitutes_def (u : (M → ℝ) → ℝ) :
    IsGaleSubstitutes u =
      ((∀ b > 0, ∀ q ∈ galePriceDomain u, ∀ q' ∈ galePriceDomain u, q' ≤ q →
        ∀ y ∈ galeDemandSet u q b, ∃ y' ∈ galeDemandSet u q' b, ∀ j, q' j = q j → y' j ≤ y j) ∧
      (∀ b b' : ℝ, 0 < b' → b' ≤ b → ∀ q ∈ galePriceDomain u,
        ∀ y ∈ galeDemandSet u q b, ∃ y' ∈ galeDemandSet u q b', y' ≤ y)) := rfl

theorem isGaleSubstitutes_iff {u : (M → ℝ) → ℝ} :
    IsGaleSubstitutes u ↔
      (∀ b > 0, ∀ q ∈ galePriceDomain u, ∀ q' ∈ galePriceDomain u, q' ≤ q →
        ∀ y ∈ galeDemandSet u q b, ∃ y' ∈ galeDemandSet u q' b, ∀ j, q' j = q j → y' j ≤ y j) ∧
      (∀ b b' : ℝ, 0 < b' → b' ≤ b → ∀ q ∈ galePriceDomain u,
        ∀ y ∈ galeDemandSet u q b, ∃ y' ∈ galeDemandSet u q b', y' ≤ y) := Iff.rfl

/-- A utility function `u` is `Σ`-Gale-substitutes if it is Gale-substitutes and whenever
`0 ∈ pdom(u)`, `b > 0`, and `q ∈ nonnegOrthant M`, every bundle `y ∈ galeDemandSet u 0 b` dominates
some bundle `y' ∈ galeDemandSet u q b`. -/
def IsSigmaGaleSubstitutes (u : (M → ℝ) → ℝ) : Prop :=
  IsGaleSubstitutes u ∧
    ((0 : M → ℝ) ∈ galePriceDomain u → ∀ b > 0, ∀ q ∈ nonnegOrthant M,
      ∀ y ∈ galeDemandSet u 0 b, ∃ y' ∈ galeDemandSet u q b, y' ≤ y)

theorem isSigmaGaleSubstitutes_def (u : (M → ℝ) → ℝ) :
    IsSigmaGaleSubstitutes u =
      (IsGaleSubstitutes u ∧
        ((0 : M → ℝ) ∈ galePriceDomain u → ∀ b > 0, ∀ q ∈ nonnegOrthant M,
          ∀ y ∈ galeDemandSet u 0 b, ∃ y' ∈ galeDemandSet u q b, y' ≤ y)) := rfl

theorem isSigmaGaleSubstitutes_iff {u : (M → ℝ) → ℝ} :
    IsSigmaGaleSubstitutes u ↔
      IsGaleSubstitutes u ∧
        ((0 : M → ℝ) ∈ galePriceDomain u → ∀ b > 0, ∀ q ∈ nonnegOrthant M,
          ∀ y ∈ galeDemandSet u 0 b, ∃ y' ∈ galeDemandSet u q b, y' ≤ y) := Iff.rfl

/-- Under extended sequential demand attainment (`HasSequentialDemandAttainment u`), the zero
price vector does not belong to `galePriceDomain u` when `u` is non-satiable. -/
theorem not_zero_mem_galePriceDomain_of_isNonSatiable {u : (M → ℝ) → ℝ}
    (hns : IsNonSatiable u) (hatt : HasSequentialDemandAttainment u) :
    (0 : M → ℝ) ∉ galePriceDomain u := by
  rintro ⟨_, b, hb, C, hC⟩
  set S : Set ℝ := u '' nonnegOrthant M
  have hS_ne : S.Nonempty := ⟨u 0, 0, zero_mem_nonnegOrthant M, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨Real.exp (C / b), ?_⟩
    rintro r ⟨y, hy_nn, rfl⟩
    rcases le_or_gt (u y) 0 with hy0 | hy_pos
    · exact le_trans hy0 (Real.exp_pos _).le
    · have hle : b * Real.log (u y) ≤ C := by
        simpa [galeObj] using hC ⟨y, ⟨hy_nn, hy_pos⟩, rfl⟩
      calc u y = Real.exp (Real.log (u y)) := (Real.exp_log hy_pos).symm
        _ ≤ Real.exp (C / b) := Real.exp_le_exp.mpr ((le_div_iff₀' hb).mpr hle)
  obtain ⟨r, _, hr_lim, hr_mem⟩ := exists_seq_tendsto_sSup hS_ne hS_bdd
  have hr_mem' : ∀ k, ∃ y, y ∈ nonnegOrthant M ∧ u y = r k := hr_mem
  choose x hx using hr_mem'
  have hu_lim : Tendsto (fun k => u (x k)) atTop (𝓝 (sSup S)) := by
    simpa [fun k => (hx k).2] using hr_lim
  have hp_lim : Tendsto (fun k => (0 : M → ℝ) ⬝ᵥ x k) atTop (𝓝 0) := by simp
  obtain ⟨xStar, hxStar_nn, hxStar_eq, _⟩ :=
    hatt (0 : M → ℝ) (zero_mem_nonnegOrthant M) 0 le_rfl x (fun k => (hx k).1)
      (sSup S) hp_lim hu_lim
  obtain ⟨y, hy_nn, hy_gt⟩ := hns xStar hxStar_nn
  have hy_le : u y ≤ sSup S := le_csSup hS_bdd ⟨y, hy_nn, rfl⟩
  linarith

/-- Under extended sequential demand attainment, `0 ∈ galePriceDomain u` if and only if `u` is
satiable. -/
theorem zero_mem_galePriceDomain_iff_isSatiable {u : (M → ℝ) → ℝ}
    (hatt : HasSequentialDemandAttainment u) :
    (0 : M → ℝ) ∈ galePriceDomain u ↔ IsSatiable u := by
  constructor
  · intro h0; by_contra hns
    rw [← not_isNonSatiable_iff_isSatiable, not_not] at hns
    exact not_zero_mem_galePriceDomain_of_isNonSatiable hns hatt h0
  · rintro ⟨xStar, hxStar_nn, hxStar_max⟩
    refine ⟨zero_mem_nonnegOrthant M, 1, zero_lt_one, Real.log (u xStar), ?_⟩
    rintro r ⟨y, ⟨hy_nn, hy_pos⟩, rfl⟩
    simpa [galeObj] using Real.log_le_log hy_pos (hxStar_max y hy_nn)

/-- For any non-satiable utility function, `Σ`-Gale-substitutes and Gale-substitutes coincide. -/
theorem isSigmaGaleSubstitutes_iff_isGaleSubstitutes_of_isNonSatiable {u : (M → ℝ) → ℝ}
    (hns : IsNonSatiable u) : IsSigmaGaleSubstitutes u ↔ IsGaleSubstitutes u := by
  refine ⟨fun h => h.1, fun hgs => ⟨hgs, fun _ b hb q _ y hy => ?_⟩⟩
  exfalso; rcases hy with ⟨hy_nn, hy_pos, hy_max⟩
  obtain ⟨z, hz_nn, hyz⟩ := hns y hy_nn
  have hz_pos : 0 < u z := lt_trans hy_pos hyz
  have hle : b * Real.log (u z) ≤ b * Real.log (u y) := by
    simpa [galeObj] using hy_max z hz_nn hz_pos
  have hlog : Real.log (u z) ≤ Real.log (u y) := (mul_le_mul_iff_right₀ hb).mp hle
  exact absurd ((Real.log_le_log_iff hz_pos hy_pos).mp hlog) (not_le_of_gt hyz)

end GaleSubstitutes

end Papers.arxiv_2402_09994
