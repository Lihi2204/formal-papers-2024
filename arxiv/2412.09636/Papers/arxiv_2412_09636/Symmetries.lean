module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Yehorchenko, "Eikonal 2.0: General
   Solutions for Modified Eikonal Equations", arXiv:2412.09636 (v1),
   https://arxiv.org/abs/2412.09636v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09636.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Ring

/-!
# Lie Point Symmetries of Modified and Generalized Eikonal Equations

Formalizes the algebraic 1-jet criterion and linearity for `IsFirstOrderPdeSymmetryOn`, the
Section 1 classification (Cases 0–12) for `u_a u_a = F(t, u, u_t)` and `u_a u_a = F(u_t)`,
complete shared-basis instantiations on singular jet loci (Cases 3, 6, 10, 11), the Case 7
skew-symmetry repair and counterexample, and Case 8 `(ε₁, ε₂) = (-1, -1)` nonexistence under
standard Lean axioms.

## Main declarations

- `exists_contDiff_jet1Ext_eq`, `isFirstOrderPdeSymmetryOn_iff_jet1`,
  `prolong1Action_generalizedEikonalJet1`, `prolong1Action_modifiedEikonalJet1_of_hasDerivAt`.
- `spaceTransSymm`–`case12Symm2`, `isFirstOrderPdeSymmetryOn_case7`,
  `case7_unconstrained_b_not_symmetry`, `not_isGeneralizedEikonalSolOn_case8_neg_neg`.
- `isFirstOrderPdeSymmetryOn_case{3,6,10,11}_basis`.

## Source correspondence & errata

- `main.tex` (`arXiv:2412.09636v1`): Section 1 (lines 52–106);
  Case 7 omits skew-symmetry `b^{μκ}(u) = -b^{κμ}(u)`.
-/

public section
noncomputable section
namespace Papers.arxiv_2412_09636

open Filter Function Manifold Set Topology
open ContinuousLinearMap (proj_apply coe_fst' coe_snd')
open scoped ContDiff

/-! ### 1. Algebraic 1-jet criterion, linearity, and prolongation master lemmas -/
section Jet1Characterization
variable {p : ℕ}

/-- Every point `(z₀, u₀, u₁) : ScalarJet1 p` is realized as `jet1Ext u z₀` for a `C^∞` `u`. -/
theorem exists_contDiff_jet1Ext_eq (z₀ : Fin p → ℝ) (u₀ : ℝ) (u₁ : Fin p → ℝ) :
    ∃ u : (Fin p → ℝ) → ℝ, ContDiff ℝ ∞ u ∧ jet1Ext u z₀ = (z₀, u₀, u₁) := by
  obtain ⟨u, hu, he⟩ := (exists_contDiff_jet3Ext_eq z₀ u₀ u₁ 0 0).mpr (by simp : IsSymmJet3 0 0)
  rw [jet3Ext_def] at he; refine ⟨u, hu, ?_⟩; rw [jet1Ext_def]
  exact Prod.ext rfl (Prod.ext (congrArg (·.2.1) he) (congrArg (·.2.2.1) he))

/-- On-shell first-order Lie point symmetry is equivalent to vanishing on algebraic 1-jets. -/
theorem isFirstOrderPdeSymmetryOn_iff_jet1 (S : Set (ScalarJet1 p))
    (X : ScalarPdeVectorField p) (H : ScalarJet1 p → ℝ) :
    IsFirstOrderPdeSymmetryOn S X H ↔ ∀ q ∈ S, H q = 0 → prolong1Action X H q = 0 := by
  rw [isFirstOrderPdeSymmetryOn_iff]
  refine ⟨fun h q hq hH ↦ ?_, fun h u _ z hz hH ↦ h (jet1Ext u z) hz hH⟩
  obtain ⟨u, hu, he⟩ := exists_contDiff_jet1Ext_eq q.1 q.2.1 q.2.2
  have hq' : jet1Ext u q.1 = q := he
  rw [← hq']; exact h u hu q.1 (hq'.symm ▸ hq) (hq'.symm ▸ hH)

/-- Vanishing of `prolong1Action` on the zero point vector field. -/
@[simp] theorem prolong1Action_zero_left (H : ScalarJet1 p → ℝ) (q : ScalarJet1 p) :
    prolong1Action (0 : ScalarPdeVectorField p) H q = 0 := by
  have h1 : (0 : ScalarPdeVectorField p).prolong1 q.1 q.2.1 q.2.2 = 0 :=
    funext fun _ ↦ ScalarPdeVectorField.prolong1_zero ..
  rw [prolong1Action_def, ScalarPdeVectorField.zero_xi, ScalarPdeVectorField.zero_eta, h1]
  exact map_zero _

/-- Scalar linearity of `prolong1Action` in the point vector field. -/
@[simp] theorem prolong1Action_smul_left (c : ℝ) (X : ScalarPdeVectorField p)
    (H : ScalarJet1 p → ℝ) (q : ScalarJet1 p) :
    prolong1Action (c • X) H q = c * prolong1Action X H q := by
  have h1 : (c • X).prolong1 q.1 q.2.1 q.2.2 = c • X.prolong1 q.1 q.2.1 q.2.2 :=
    funext fun i ↦ ScalarPdeVectorField.prolong1_smul c X q.1 q.2.1 q.2.2 i
  rw [prolong1Action_def, prolong1Action_def, ScalarPdeVectorField.smul_xi,
    ScalarPdeVectorField.smul_eta, h1]
  change (fderiv ℝ H q) (c • (X.xi q.1 q.2.1, X.eta q.1 q.2.1, X.prolong1 q.1 q.2.1 q.2.2)) = _
  rw [map_smul, smul_eq_mul]

/-- Negation linearity of `prolong1Action` in the point vector field. -/
@[simp] theorem prolong1Action_neg_left (X : ScalarPdeVectorField p) (H : ScalarJet1 p → ℝ)
    (q : ScalarJet1 p) : prolong1Action (-X) H q = -prolong1Action X H q := by
  simpa using prolong1Action_smul_left (-1 : ℝ) X H q

/-- Additivity of `prolong1Action` in smooth point vector fields. -/
theorem prolong1Action_add_left {X Y : ScalarPdeVectorField p} (hX : X.IsSmooth)
    (hY : Y.IsSmooth) (H : ScalarJet1 p → ℝ) (q : ScalarJet1 p) :
    prolong1Action (X + Y) H q = prolong1Action X H q + prolong1Action Y H q := by
  have h1 : (X + Y).prolong1 q.1 q.2.1 q.2.2 =
      X.prolong1 q.1 q.2.1 q.2.2 + Y.prolong1 q.1 q.2.1 q.2.2 :=
    funext fun i ↦ hX.prolong1_add hY q.1 q.2.1 q.2.2 i
  rw [prolong1Action_def, prolong1Action_def, prolong1Action_def, ScalarPdeVectorField.add_xi,
    ScalarPdeVectorField.add_eta, h1, ← Prod.mk_add_mk, ← Prod.mk_add_mk, map_add]

/-- Finite-sum linearity of `prolong1Action` in smooth point vector fields. -/
theorem prolong1Action_sum_left {ι : Type*} (t : Finset ι) (f : ι → ScalarPdeVectorField p)
    (hf : ∀ a ∈ t, (f a).IsSmooth) (H : ScalarJet1 p → ℝ) (q : ScalarJet1 p) :
    prolong1Action (∑ a ∈ t, f a) H q = ∑ a ∈ t, prolong1Action (f a) H q := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, prolong1Action_add_left
      (hf a (Finset.mem_cons_self a s))
      (ScalarPdeVectorField.isSmooth_sum s f fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)) H q,
      ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)]

/-- The zero point vector field is always a first-order PDE symmetry. -/
theorem isFirstOrderPdeSymmetryOn_zero (S : Set (ScalarJet1 p)) (H : ScalarJet1 p → ℝ) :
    IsFirstOrderPdeSymmetryOn S (0 : ScalarPdeVectorField p) H := by
  rw [isFirstOrderPdeSymmetryOn_iff_jet1]; simp

/-- Scalar multiple closure of first-order PDE symmetries. -/
theorem IsFirstOrderPdeSymmetryOn.smul {S : Set (ScalarJet1 p)} {X : ScalarPdeVectorField p}
    {H : ScalarJet1 p → ℝ} (hX : IsFirstOrderPdeSymmetryOn S X H) (k : ℝ) :
    IsFirstOrderPdeSymmetryOn S (k • X) H := by
  rw [isFirstOrderPdeSymmetryOn_iff_jet1] at hX ⊢; intro q hq hH; simp [hX q hq hH]

/-- Negation closure of first-order PDE symmetries. -/
theorem IsFirstOrderPdeSymmetryOn.neg {S : Set (ScalarJet1 p)} {X : ScalarPdeVectorField p}
    {H : ScalarJet1 p → ℝ} (hX : IsFirstOrderPdeSymmetryOn S X H) :
    IsFirstOrderPdeSymmetryOn S (-X) H := by simpa using hX.smul (-1 : ℝ)

/-- Additive closure of first-order PDE symmetries for smooth vector fields. -/
theorem IsFirstOrderPdeSymmetryOn.add {S : Set (ScalarJet1 p)}
    {X Y : ScalarPdeVectorField p} {H : ScalarJet1 p → ℝ}
    (hX : IsFirstOrderPdeSymmetryOn S X H) (hY : IsFirstOrderPdeSymmetryOn S Y H)
    (hXs : X.IsSmooth) (hYs : Y.IsSmooth) : IsFirstOrderPdeSymmetryOn S (X + Y) H := by
  rw [isFirstOrderPdeSymmetryOn_iff_jet1] at hX hY ⊢
  intro q hq hH; rw [prolong1Action_add_left hXs hYs H q, hX q hq hH, hY q hq hH, add_zero]

/-- Subtraction closure of first-order PDE symmetries for smooth vector fields. -/
theorem IsFirstOrderPdeSymmetryOn.sub {S : Set (ScalarJet1 p)}
    {X Y : ScalarPdeVectorField p} {H : ScalarJet1 p → ℝ}
    (hX : IsFirstOrderPdeSymmetryOn S X H) (hY : IsFirstOrderPdeSymmetryOn S Y H)
    (hXs : X.IsSmooth) (hYs : Y.IsSmooth) : IsFirstOrderPdeSymmetryOn S (X - Y) H := by
  rw [sub_eq_add_neg]; exact hX.add hY.neg hXs hYs.neg

/-- Finite-sum closure of first-order PDE symmetries for smooth vector fields. -/
theorem isFirstOrderPdeSymmetryOn_sum {ι : Type*} (S : Set (ScalarJet1 p))
    (t : Finset ι) (f : ι → ScalarPdeVectorField p) {H : ScalarJet1 p → ℝ}
    (hf : ∀ a ∈ t, IsFirstOrderPdeSymmetryOn S (f a) H) (hs : ∀ a ∈ t, (f a).IsSmooth) :
    IsFirstOrderPdeSymmetryOn S (∑ a ∈ t, f a) H := by
  rw [isFirstOrderPdeSymmetryOn_iff_jet1]; intro q hq hH; rw [prolong1Action_sum_left t f hs H q]
  exact Finset.sum_eq_zero fun a ha ↦ (isFirstOrderPdeSymmetryOn_iff_jet1 S (f a) H).mp
    (hf a ha) q hq hH

end Jet1Characterization

section MasterProlong1

private abbrev clmProj {p : ℕ} (k : Fin p) : (Fin p → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) k
private abbrev jet1Snd (n : ℕ) : ScalarJet1 (n + 1) →L[ℝ] (ℝ × (Fin (n + 1) → ℝ)) :=
  ContinuousLinearMap.snd ℝ (Fin (n + 1) → ℝ) (ℝ × (Fin (n + 1) → ℝ))
private abbrev jet1BaseProj (n : ℕ) : ScalarJet1 (n + 1) →L[ℝ] (ℝ × ℝ × ℝ) :=
  ((clmProj 0).comp (ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) _)).prod
    (((ContinuousLinearMap.fst ℝ ℝ _).comp (jet1Snd n)).prod
      ((clmProj 0).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp (jet1Snd n))))
private abbrev jet1SpaceDerivProj {n : ℕ} (a : Fin n) : ScalarJet1 (n + 1) →L[ℝ] ℝ :=
  (clmProj a.succ).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp (jet1Snd n))

private lemma hasFDerivAt_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (x : E) : HasFDerivAt (fun r ↦ L r ^ 2) ((2 * L x) • L) x :=
  (by simpa using hasDerivAt_pow 2 (L x) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * L x) (L x)).comp_hasFDerivAt x L.hasFDerivAt

private lemma hasFDerivAt_generalizedEikonalJet1 {n : ℕ} {F : ℝ → ℝ → ℝ → ℝ}
    {q : ScalarJet1 (n + 1)} {L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ}
    (hF : HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ F r.1 r.2.1 r.2.2) L (q.1 0, q.2.1, q.2.2 0)) :
    HasFDerivAt (generalizedEikonalJet1 F)
      ((∑ a : Fin n, (2 * q.2.2 a.succ) • jet1SpaceDerivProj a) - L.comp (jet1BaseProj n)) q := by
  have heq : generalizedEikonalJet1 F = fun r : ScalarJet1 (n + 1) ↦
      (∑ a : Fin n, (jet1SpaceDerivProj a r) ^ 2) -
        (fun s : ℝ × ℝ × ℝ ↦ F s.1 s.2.1 s.2.2) (jet1BaseProj n r) :=
    funext fun r ↦ generalizedEikonalJet1_apply F r
  rw [heq]
  exact (HasFDerivAt.fun_sum fun a _ ↦ hasFDerivAt_sq (jet1SpaceDerivProj a) q).sub
    (by simpa [Function.comp_def] using hF.comp q (jet1BaseProj n).hasFDerivAt)

/-- Master formula for `prolong1Action X (generalizedEikonalJet1 F) q` given a Fréchet derivative
`L` of uncurried `F` at `(q.1 0, q.2.1, q.2.2 0)`. -/
theorem prolong1Action_generalizedEikonalJet1_of_hasFDerivAt {n : ℕ}
    (X : ScalarPdeVectorField (n + 1)) {F : ℝ → ℝ → ℝ → ℝ}
    {q : ScalarJet1 (n + 1)} {L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ}
    (hF : HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ F r.1 r.2.1 r.2.2) L (q.1 0, q.2.1, q.2.2 0)) :
    prolong1Action X (generalizedEikonalJet1 F) q =
      (∑ a : Fin n, 2 * q.2.2 a.succ * X.prolong1 q.1 q.2.1 q.2.2 a.succ) -
        (X.xi q.1 q.2.1 0 * L (1, 0, 0) + X.eta q.1 q.2.1 * L (0, 1, 0) +
          X.prolong1 q.1 q.2.1 q.2.2 0 * L (0, 0, 1)) := by
  rw [prolong1Action_def, (hasFDerivAt_generalizedEikonalJet1 hF).fderiv]
  simp only [sub_apply, sum_apply, smul_apply, smul_eq_mul]
  change (∑ a : Fin n, 2 * q.2.2 a.succ * X.prolong1 q.1 q.2.1 q.2.2 a.succ) -
      L (X.xi q.1 q.2.1 0, X.eta q.1 q.2.1, X.prolong1 q.1 q.2.1 q.2.2 0) = _
  have hdec : (X.xi q.1 q.2.1 0, X.eta q.1 q.2.1, X.prolong1 q.1 q.2.1 q.2.2 0) =
      X.xi q.1 q.2.1 0 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        X.eta q.1 q.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        X.prolong1 q.1 q.2.1 q.2.2 0 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hdec, map_add, map_add, map_smul, map_smul, map_smul]
  simp [smul_eq_mul]

/-- Master formula for `prolong1Action X (generalizedEikonalJet1 F) q` for differentiable `F`,
`X`. -/
theorem prolong1Action_generalizedEikonalJet1 {n : ℕ} (X : ScalarPdeVectorField (n + 1))
    {F : ℝ → ℝ → ℝ → ℝ} {q : ScalarJet1 (n + 1)}
    (hF : DifferentiableAt ℝ (fun r : ℝ × ℝ × ℝ ↦ F r.1 r.2.1 r.2.2) (q.1 0, q.2.1, q.2.2 0))
    (heta : DifferentiableAt ℝ (fun p ↦ X.eta p.1 p.2) (q.1, q.2.1))
    (hxi : ∀ m, DifferentiableAt ℝ (fun p ↦ X.xi p.1 p.2 m) (q.1, q.2.1)) :
    let L := fderiv ℝ (fun r : ℝ × ℝ × ℝ ↦ F r.1 r.2.1 r.2.2) (q.1 0, q.2.1, q.2.2 0)
    prolong1Action X (generalizedEikonalJet1 F) q =
      (∑ a : Fin n, 2 * q.2.2 a.succ *
        (indepPartial a.succ (fun p ↦ X.eta p.1 p.2) q.1 q.2.1 +
          q.2.2 a.succ * depPartial (fun p ↦ X.eta p.1 p.2) q.1 q.2.1 -
          ∑ m : Fin (n + 1), q.2.2 m *
            (indepPartial a.succ (fun p ↦ X.xi p.1 p.2 m) q.1 q.2.1 +
              q.2.2 a.succ * depPartial (fun p ↦ X.xi p.1 p.2 m) q.1 q.2.1))) -
      (X.xi q.1 q.2.1 0 * L (1, 0, 0) + X.eta q.1 q.2.1 * L (0, 1, 0) +
        (indepPartial 0 (fun p ↦ X.eta p.1 p.2) q.1 q.2.1 +
          q.2.2 0 * depPartial (fun p ↦ X.eta p.1 p.2) q.1 q.2.1 -
          ∑ m : Fin (n + 1), q.2.2 m *
            (indepPartial 0 (fun p ↦ X.xi p.1 p.2 m) q.1 q.2.1 +
              q.2.2 0 * depPartial (fun p ↦ X.xi p.1 p.2 m) q.1 q.2.1)) * L (0, 0, 1)) := by
  intro L
  rw [prolong1Action_generalizedEikonalJet1_of_hasFDerivAt X hF.hasFDerivAt]
  simp_rw [ScalarPdeVectorField.prolong1_eq_coord X _ q.2.2 heta hxi]; rfl

/-- Master formula for `prolong1Action X (modifiedEikonalJet1 F) q` given `HasDerivAt F d`. -/
theorem prolong1Action_modifiedEikonalJet1_of_hasDerivAt {n : ℕ}
    (X : ScalarPdeVectorField (n + 1)) {F : ℝ → ℝ} {q : ScalarJet1 (n + 1)} {d : ℝ}
    (hF : HasDerivAt F d (q.2.2 0)) :
    prolong1Action X (modifiedEikonalJet1 F) q =
      (∑ a : Fin n, 2 * q.2.2 a.succ * X.prolong1 q.1 q.2.1 q.2.2 a.succ) -
        X.prolong1 q.1 q.2.1 q.2.2 0 * d := by
  have heq : (modifiedEikonalJet1 F : ScalarJet1 (n + 1) → ℝ) =
      generalizedEikonalJet1 (fun _ _ w ↦ F w) :=
    funext fun r ↦ by simp only [modifiedEikonalJet1_apply, generalizedEikonalJet1_apply]
  have hcomp : HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ F r.2.2)
      (d • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      (q.1 0, q.2.1, q.2.2 0) :=
    hF.comp_hasFDerivAt (q.1 0, q.2.1, q.2.2 0)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  rw [heq, prolong1Action_generalizedEikonalJet1_of_hasFDerivAt X hcomp]; simp

end MasterProlong1

/-! ### 2. Named Lie point symmetry operators for Cases 0–12 -/
section BasisOperators

/-- Spatial translation symmetry `∂_{x_a}` along the `a`-th spatial coordinate. -/
def spaceTransSymm {n : ℕ} (a : Fin n) : ScalarPdeVectorField (n + 1) :=
  ScalarPdeVectorField.coordTrans a.succ

/-- Unfolding of `spaceTransSymm`. -/
theorem spaceTransSymm_def {n : ℕ} (a : Fin n) :
    spaceTransSymm a = ScalarPdeVectorField.coordTrans a.succ := by rfl

/-- Time translation symmetry `∂_t = ∂_{x_0}`. -/
def timeTransSymm (n : ℕ) : ScalarPdeVectorField (n + 1) := ScalarPdeVectorField.coordTrans 0

/-- Unfolding of `timeTransSymm`. -/
theorem timeTransSymm_def (n : ℕ) :
    timeTransSymm n = ScalarPdeVectorField.coordTrans 0 := by rfl

/-- Dependent-variable translation symmetry `∂_u`. -/
def fieldTransSymm (n : ℕ) : ScalarPdeVectorField (n + 1) :=
  ScalarPdeVectorField.fieldTrans (n + 1)

/-- Unfolding of `fieldTransSymm`. -/
theorem fieldTransSymm_def (n : ℕ) :
    fieldTransSymm n = ScalarPdeVectorField.fieldTrans (n + 1) := by rfl
/-- Spatial rotation generator `J_{ab} = x_a ∂_{x_b} - x_b ∂_{x_a}`. -/
def spaceRotSymm {n : ℕ} (a b : Fin n) : ScalarPdeVectorField (n + 1) :=
  ⟨fun z _ ↦ z a.succ • Pi.single b.succ 1 - z b.succ • Pi.single a.succ 1, fun _ _ ↦ 0⟩
/-- Simultaneous spacetime and field scaling operator `D = t ∂_t + u ∂_u + ∑_a x_a ∂_{x_a}`. -/
def scalingSymm (n : ℕ) : ScalarPdeVectorField (n + 1) := ⟨fun z _ ↦ z, fun _ u ↦ u⟩
/-- Case 1 extra symmetry `2 ∂_t - δ ∑_a x_a ∂_{x_a}` for `u_a u_a = exp(δ t) f(u, u_t)`. -/
def case1Symm (n : ℕ) (δ : ℝ) : ScalarPdeVectorField (n + 1) :=
  ⟨fun z _ ↦ Fin.cases 2 (fun a ↦ -δ * z a.succ), fun _ _ ↦ 0⟩
/-- Case 2 extra symmetry `2 ∂_u - ∑_a x_a ∂_{x_a}` for `u_a u_a = exp(u) h(u_t)`. -/
def case2Symm (n : ℕ) : ScalarPdeVectorField (n + 1) :=
  ⟨fun z _ ↦ Fin.cases 0 (fun a ↦ -z a.succ), fun _ _ ↦ 2⟩
/-- Case 3 extra symmetry `2 t ∂_t + 2 u ∂_u + δ ∑_a x_a ∂_{x_a}`. -/
def case3Symm (n : ℕ) (δ : ℝ) : ScalarPdeVectorField (n + 1) :=
  ⟨fun z _ ↦ Fin.cases (2 * z 0) (fun a ↦ δ * z a.succ), fun _ u ↦ 2 * u⟩
/-- Case 5 extra symmetry `∑_a x_a ∂_{x_a} - 2 t ∂_u` for `u_a u_a = exp(u_t)`. -/
def case5Symm (n : ℕ) : ScalarPdeVectorField (n + 1) :=
  ⟨fun z _ ↦ Fin.cases 0 (fun a ↦ z a.succ), fun z _ ↦ -2 * z 0⟩
/-- Case 6 extra symmetry `(β - 2) ∑_a x_a ∂_{x_a} - 2 u ∂_u` for `u_a u_a = |u_t|^β`. -/
def case6Symm (n : ℕ) (β : ℝ) : ScalarPdeVectorField (n + 1) :=
  ⟨fun z _ ↦ Fin.cases 0 (fun a ↦ (β - 2) * z a.succ), fun _ u ↦ -2 * u⟩
/-- Minkowski metric diagonal entries `g_{00} = 1`, `g_{aa} = -1` on `ℝ^{1,3}`. -/
def case7MinkowskiMetric : Fin 4 → ℝ := Fin.cases 1 (fun _ ↦ -1)
/-- Case 7 general symmetry operator on `ℝ^{1,3}` for `u_a u_a = u_t^2` (lines 70–75). -/
def case7Symm (c : Fin 4 → ℝ → ℝ) (b : Fin 4 → Fin 4 → ℝ → ℝ) (d : ℝ → ℝ)
    (a : Fin 4 → ℝ → ℝ) (η : ℝ → ℝ) : ScalarPdeVectorField 4 where
  xi z u κ := 2 * (∑ μ : Fin 4, case7MinkowskiMetric μ * c μ u * z μ) * z κ -
    c κ u * (∑ μ : Fin 4, case7MinkowskiMetric μ * z μ ^ 2) +
    (∑ μ : Fin 4, case7MinkowskiMetric μ * b μ κ u * z μ) + d u * z κ + a κ u
  eta _ u := η u
/-- Signed Minkowski norm squared `s^2 = ∑_a x_a^2 - ε_1 u^2 - ε_2 t^2` of Case 8. -/
def case8MinkowskiSq {n : ℕ} (ε₁ ε₂ : ℝ) (z : Fin (n + 1) → ℝ) (u : ℝ) : ℝ :=
  (∑ a : Fin n, z a.succ ^ 2) - ε₁ * u ^ 2 - ε₂ * z 0 ^ 2
/-- Case 8 symmetry `J_{ua} = u ∂_{x_a} + ε_1 x_a ∂_u`. -/
def case8JuaSymm {n : ℕ} (ε₁ : ℝ) (a : Fin n) : ScalarPdeVectorField (n + 1) :=
  ⟨fun _ u ↦ u • Pi.single a.succ 1, fun z _ ↦ ε₁ * z a.succ⟩
/-- Case 8 symmetry `J_{ta} = t ∂_{x_a} + ε_2 x_a ∂_t`. -/
def case8JtaSymm {n : ℕ} (ε₂ : ℝ) (a : Fin n) : ScalarPdeVectorField (n + 1) :=
  ⟨fun z _ ↦ z 0 • Pi.single a.succ 1 + (ε₂ * z a.succ) • Pi.single 0 1, fun _ _ ↦ 0⟩
/-- Case 8 symmetry `J_{ut} = u ∂_t - ε_1 ε_2 t ∂_u`. -/
def case8JutSymm (n : ℕ) (ε₁ ε₂ : ℝ) : ScalarPdeVectorField (n + 1) :=
  ⟨fun _ u ↦ u • Pi.single 0 1, fun z _ ↦ -ε₁ * ε₂ * z 0⟩
/-- Case 8 conformal symmetry `K_a = 2 x_a D - s^2 ∂_{x_a}`. -/
def case8KaSymm {n : ℕ} (ε₁ ε₂ : ℝ) (a : Fin n) : ScalarPdeVectorField (n + 1) :=
  ⟨fun z u ↦ (2 * z a.succ) • z - case8MinkowskiSq ε₁ ε₂ z u • Pi.single a.succ 1,
    fun z u ↦ 2 * z a.succ * u⟩
/-- Case 8 conformal symmetry `K_u = 2 u D + ε_1 s^2 ∂_u`. -/
def case8KuSymm (n : ℕ) (ε₁ ε₂ : ℝ) : ScalarPdeVectorField (n + 1) :=
  ⟨fun z u ↦ (2 * u) • z, fun z u ↦ 2 * u ^ 2 + ε₁ * case8MinkowskiSq ε₁ ε₂ z u⟩
/-- Case 8 conformal symmetry `K_t = 2 t D + ε_2 s^2 ∂_t`. -/
def case8KtSymm (n : ℕ) (ε₁ ε₂ : ℝ) : ScalarPdeVectorField (n + 1) :=
  ⟨fun z u ↦ (2 * z 0) • z + (ε₂ * case8MinkowskiSq ε₁ ε₂ z u) • Pi.single 0 1,
    fun z u ↦ 2 * z 0 * u⟩
/-- Case 9 first extra symmetry `t ∂_t + 2 ∂_u`. -/
def case9Symm1 (n : ℕ) : ScalarPdeVectorField (n + 1) :=
  ⟨fun z _ ↦ z 0 • Pi.single 0 1, fun _ _ ↦ 2⟩
/-- Case 9 second extra symmetry `(t^2 - 4 ε_1 ε_2 exp(u)) ∂_t + 4 t ∂_u`. -/
def case9Symm2 (n : ℕ) (ε₁ ε₂ : ℝ) : ScalarPdeVectorField (n + 1) :=
  ⟨fun z u ↦ (z 0 ^ 2 - 4 * ε₁ * ε₂ * Real.exp u) • Pi.single 0 1, fun z _ ↦ 4 * z 0⟩
/-- Case 10 first extra symmetry `cos t tan u ∂_t - sin t ∂_u`. -/
def case10Symm1 (n : ℕ) : ScalarPdeVectorField (n + 1) :=
  ⟨fun z u ↦ (Real.cos (z 0) * Real.tan u) • Pi.single 0 1, fun z _ ↦ -Real.sin (z 0)⟩
/-- Case 10 second extra symmetry `sin t tan u ∂_t + cos t ∂_u`. -/
def case10Symm2 (n : ℕ) : ScalarPdeVectorField (n + 1) :=
  ⟨fun z u ↦ (Real.sin (z 0) * Real.tan u) • Pi.single 0 1, fun z _ ↦ Real.cos (z 0)⟩
/-- Case 11 first extra symmetry `cosh t tan u ∂_t + sinh t ∂_u`. -/
def case11Symm1 (n : ℕ) : ScalarPdeVectorField (n + 1) :=
  ⟨fun z u ↦ (Real.cosh (z 0) * Real.tan u) • Pi.single 0 1, fun z _ ↦ Real.sinh (z 0)⟩
/-- Case 11 second extra symmetry `sinh t tan u ∂_t + cosh t ∂_u`. -/
def case11Symm2 (n : ℕ) : ScalarPdeVectorField (n + 1) :=
  ⟨fun z u ↦ (Real.sinh (z 0) * Real.tan u) • Pi.single 0 1, fun z _ ↦ Real.cosh (z 0)⟩
/-- Case 12 first extra symmetry `cosh t tanh u ∂_t - sinh t ∂_u`. -/
def case12Symm1 (n : ℕ) : ScalarPdeVectorField (n + 1) :=
  ⟨fun z u ↦ (Real.cosh (z 0) * Real.tanh u) • Pi.single 0 1, fun z _ ↦ -Real.sinh (z 0)⟩
/-- Case 12 second extra symmetry `sinh t tanh u ∂_t - cosh t ∂_u`. -/
def case12Symm2 (n : ℕ) : ScalarPdeVectorField (n + 1) :=
  ⟨fun z u ↦ (Real.sinh (z 0) * Real.tanh u) • Pi.single 0 1, fun z _ ↦ -Real.cosh (z 0)⟩

end BasisOperators

/-! ### 3. Symmetry proofs for Cases 0–12 and Case 7 counterexample -/
section SymmetryProofs

private abbrev πz {p : ℕ} (k : Fin p) : (Fin p → ℝ) × ℝ →L[ℝ] ℝ :=
  (clmProj k).comp (ContinuousLinearMap.fst ℝ (Fin p → ℝ) ℝ)
private abbrev πu (p : ℕ) : (Fin p → ℝ) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Fin p → ℝ) ℝ
private abbrev prodT : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private abbrev prodU : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private abbrev prodW : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private lemma πz_single {p : ℕ} (k i : Fin p) :
    πz k (Pi.single i 1, (0 : ℝ)) = (Pi.single i (1 : ℝ) : Fin p → ℝ) k := rfl
private lemma πz_unit {p : ℕ} (k : Fin p) : πz k (0, (1 : ℝ)) = 0 := rfl
private lemma πu_single {p : ℕ} (i : Fin p) : πu p (Pi.single i 1, (0 : ℝ)) = 0 := rfl
private lemma πu_unit (p : ℕ) : πu p (0, (1 : ℝ)) = 1 := rfl

private lemma hasFDerivAt_mul_uw {g h : ℝ → ℝ} {dg dh : ℝ} (t u w : ℝ)
    (hg : HasDerivAt g dg u) (hh : HasDerivAt h dh w) :
    HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ g r.2.1 * h r.2.2)
      ((dg * h w) • prodU + (g u * dh) • prodW) (t, u, w) := by
  simpa [smul_add, add_smul, mul_comm, mul_assoc, mul_left_comm, smul_smul, add_comm] using
    (hg.comp_hasFDerivAt (t, u, w) prodU.hasFDerivAt).fun_mul
      (hh.comp_hasFDerivAt (t, u, w) prodW.hasFDerivAt)

private lemma hasFDerivAt_mul_tu {f g : ℝ → ℝ} {df dg t u : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg u) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ f p.1 * g p.2)
      ((df * g u) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (f t * dg) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, u) := by
  simpa [smul_add, add_smul, mul_comm, mul_assoc, mul_left_comm, smul_smul, add_comm] using
    (hf.comp_hasFDerivAt (t, u) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).fun_mul
      (hg.comp_hasFDerivAt (t, u) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)

private lemma hasDerivAt_abs_rpow {x : ℝ} (p : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ p) (p * |x| ^ p * x⁻¹) x := by
  rcases hx.lt_or_gt with hneg | hpos
  · have hev : (fun y : ℝ ↦ |y| ^ p) =ᶠ[𝓝 x] fun y ↦ (-y) ^ p :=
      Filter.eventually_of_mem (Iio_mem_nhds hneg) fun y (hy : y < 0) ↦ by simp [abs_of_neg hy]
    have heq : p * (-x) ^ (p - 1) * -1 = p * |x| ^ p * x⁻¹ := by
      rw [abs_of_neg hneg, Real.rpow_sub (neg_pos.mpr hneg), Real.rpow_one]
      field_simp [(neg_pos.mpr hneg).ne', hx]
    exact heq ▸ ((Real.hasDerivAt_rpow_const (Or.inl (neg_ne_zero.mpr hx))).comp x
      (hasDerivAt_neg x)).congr_of_eventuallyEq hev
  · have hev : (fun y : ℝ ↦ |y| ^ p) =ᶠ[𝓝 x] fun y ↦ y ^ p :=
      Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun y (hy : 0 < y) ↦ by simp [abs_of_pos hy]
    have heq : p * x ^ (p - 1) = p * |x| ^ p * x⁻¹ := by
      rw [abs_of_pos hpos, Real.rpow_sub hpos, Real.rpow_one]; field_simp [hpos.ne']
    exact heq ▸ (Real.hasDerivAt_rpow_const (Or.inl hx)).congr_of_eventuallyEq hev

private lemma hasDerivAt_inv_sq {g : ℝ → ℝ} {dg u : ℝ} (hg : HasDerivAt g dg u)
    (hgnz : g u ≠ 0) : HasDerivAt (fun x ↦ (g x)⁻¹ ^ 2) (-2 * dg / g u ^ 3) u := by
  have heq : 2 * (g u)⁻¹ * (-dg / g u ^ 2) = -2 * dg / g u ^ 3 := by field_simp [hgnz]
  simpa [Function.comp_def, heq] using
    (by simpa using hasDerivAt_pow 2 (g u)⁻¹ : HasDerivAt (· ^ 2) (2 * (g u)⁻¹) (g u)⁻¹).comp u
      (hg.inv hgnz)

private lemma hasDerivAt_tanh_self (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
  have hsq : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    simpa [sq] using Real.cosh_sq_sub_sinh_sq x
  simpa [hsq, sq] using (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x)
    (Real.cosh_pos x).ne'

private lemma sum_mul_single_mul {p : ℕ} (u₁ : Fin p → ℝ) (k : Fin p) (c : ℝ) :
    (∑ m : Fin p, u₁ m * ((Pi.single k (1 : ℝ) : Fin p → ℝ) m * c)) = u₁ k * c := by
  rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [hm]) (by simp)]; simp

private lemma sum_skew_eq_zero {ι : Type*} [Fintype ι] (f : ι → ι → ℝ)
    (hf : ∀ i j, f i j = -f j i) : (∑ i : ι, ∑ j : ι, f i j) = 0 := by
  have h : (∑ i : ι, ∑ j : ι, f i j) = -(∑ i : ι, ∑ j : ι, f i j) := by
    calc (∑ i : ι, ∑ j : ι, f i j) = ∑ j : ι, ∑ i : ι, f i j := Finset.sum_comm
      _ = ∑ j : ι, ∑ i : ι, -f j i :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ hf i j
      _ = -(∑ i : ι, ∑ j : ι, f i j) := by simp only [Finset.sum_neg_distrib]
  linarith

private lemma prolong1_of_hasFDerivAt {p : ℕ} (X : ScalarPdeVectorField p)
    {z : Fin p → ℝ} {u : ℝ} (u₁ : Fin p → ℝ) (i : Fin p)
    {Lη : (Fin p → ℝ) × ℝ →L[ℝ] ℝ} {Lξ : Fin p → ((Fin p → ℝ) × ℝ →L[ℝ] ℝ)}
    (hη : HasFDerivAt (fun q : (Fin p → ℝ) × ℝ ↦ X.eta q.1 q.2) Lη (z, u))
    (hξ : ∀ m, HasFDerivAt (fun q : (Fin p → ℝ) × ℝ ↦ X.xi q.1 q.2 m) (Lξ m) (z, u)) :
    X.prolong1 z u u₁ i = Lη (Pi.single i 1, 0) + u₁ i * Lη (0, 1) -
      ∑ m : Fin p, u₁ m * (Lξ m (Pi.single i 1, 0) + u₁ i * Lξ m (0, 1)) := by
  rw [ScalarPdeVectorField.prolong1_eq_coord X i u₁ hη.differentiableAt
    (fun m ↦ (hξ m).differentiableAt), indepPartial_of_hasFDerivAt i hη,
    depPartial_of_hasFDerivAt hη]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [indepPartial_of_hasFDerivAt i (hξ m), depPartial_of_hasFDerivAt (hξ m)]

private lemma prolong1_lin_swap {n : ℕ} {X : ScalarPdeVectorField (n + 1)}
    (k l : Fin (n + 1)) (α β : ℝ)
    (hξ : ∀ z u, X.xi z u = (α * z k) • Pi.single l 1 + (β * z l) • Pi.single k 1)
    (hη : ∀ z u, X.eta z u = 0) (q : ScalarJet1 (n + 1)) (i : Fin (n + 1)) :
    X.prolong1 q.1 q.2.1 q.2.2 i =
      -(α * q.2.2 l * (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) k +
        β * q.2.2 k * (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) l) := by
  have hηf : HasFDerivAt (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ X.eta p.1 p.2)
      (0 : (Fin (n + 1) → ℝ) × ℝ →L[ℝ] ℝ) (q.1, q.2.1) := by
    simp_rw [hη]; exact hasFDerivAt_const (0 : ℝ) (q.1, q.2.1)
  have hξf : ∀ m, HasFDerivAt (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ X.xi p.1 p.2 m)
      ((α * (Pi.single l (1 : ℝ) : Fin (n + 1) → ℝ) m) • πz k +
        (β * (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ) m) • πz l) (q.1, q.2.1) := fun m ↦ by
    have hfun : (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ X.xi p.1 p.2 m) = fun p ↦
        (α * (Pi.single l (1 : ℝ) : Fin (n + 1) → ℝ) m) * p.1 k +
          (β * (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ) m) * p.1 l :=
      funext fun p ↦ by simp only [hξ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfun]; exact ((πz k).hasFDerivAt.const_mul _).fun_add ((πz l).hasFDerivAt.const_mul _)
  rw [prolong1_of_hasFDerivAt X q.2.2 i hηf hξf]
  simp only [add_apply, smul_apply, smul_eq_mul, πz_single, πz_unit, zero_apply, mul_zero,
    add_zero]
  have hm : ∀ m, q.2.2 m * (α * (Pi.single l (1 : ℝ) : Fin (n + 1) → ℝ) m *
      (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) k + β * (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ) m *
      (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) l) =
      q.2.2 m * ((Pi.single l (1 : ℝ) : Fin (n + 1) → ℝ) m *
        (α * (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) k)) +
      q.2.2 m * ((Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ) m *
        (β * (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) l)) := fun _ ↦ by ring
  rw [Finset.sum_congr rfl fun m _ ↦ hm m, Finset.sum_add_distrib,
    sum_mul_single_mul, sum_mul_single_mul]; ring

private lemma prolong1_diag_affine {n : ℕ} {X : ScalarPdeVectorField (n + 1)}
    {α₀ c₀ α₁ β₀ β₁ γ : ℝ}
    (hξ : ∀ z u, X.xi z u = Fin.cases (α₀ * z 0 + c₀) (fun a ↦ α₁ * z a.succ))
    (hη : ∀ z u, X.eta z u = β₀ * z 0 + β₁ * u + γ)
    (z : Fin (n + 1) → ℝ) (u : ℝ) (u₁ : Fin (n + 1) → ℝ) :
    X.prolong1 z u u₁ 0 = β₀ + (β₁ - α₀) * u₁ 0 ∧
      (∑ a : Fin n, 2 * u₁ a.succ * X.prolong1 z u u₁ a.succ) =
        2 * (β₁ - α₁) * ∑ a : Fin n, u₁ a.succ ^ 2 := by
  have hηf : HasFDerivAt (fun q : (Fin (n + 1) → ℝ) × ℝ ↦ X.eta q.1 q.2)
      (β₀ • πz 0 + β₁ • πu (n + 1)) (z, u) := by
    simp_rw [hη]; exact (((πz 0).hasFDerivAt.const_mul β₀).fun_add
      ((πu (n + 1)).hasFDerivAt.const_mul β₁)).add_const γ
  have hξf : ∀ m, HasFDerivAt (fun q : (Fin (n + 1) → ℝ) × ℝ ↦ X.xi q.1 q.2 m)
      (Fin.cases (α₀ • πz 0) (fun a ↦ α₁ • πz a.succ) m) (z, u) := fun m ↦ by
    simp_rw [hξ]; refine Fin.cases ?_ (fun a ↦ ?_) m
    · simpa using ((πz 0).hasFDerivAt.const_mul α₀).add_const c₀
    · exact (πz a.succ).hasFDerivAt.const_mul α₁
  have hp : ∀ i : Fin (n + 1), X.prolong1 z u u₁ i =
      β₀ * (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) 0 + u₁ i * β₁ -
        ∑ m : Fin (n + 1), u₁ m * Fin.cases (α₀ * (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) 0)
          (fun a ↦ α₁ * (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) a.succ) m := fun i ↦ by
    rw [prolong1_of_hasFDerivAt X u₁ i hηf hξf]
    simp only [add_apply, smul_apply, smul_eq_mul, πz_single, πz_unit, πu_single, πu_unit,
      mul_zero, mul_one, add_zero, zero_add]
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
    rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨a, rfl⟩ <;> simp
  refine ⟨by rw [hp 0, Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ,
    Pi.single_eq_same, mul_one, Pi.single_eq_of_ne (Fin.succ_ne_zero _), mul_zero,
    Finset.sum_const_zero, add_zero]; ring, ?_⟩
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hp a.succ, Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero a).symm,
    mul_zero, zero_add]
  rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp only [Pi.single_eq_same, mul_one]; ring

private lemma isFirstOrderPdeSymmetryOn_diag_uw {n : ℕ} (S : Set (ScalarJet1 (n + 1)))
    (X : ScalarPdeVectorField (n + 1)) (α₀ α₁ β₁ γ : ℝ) (g h : ℝ → ℝ)
    (hh : ∀ q ∈ S, DifferentiableAt ℝ h (q.2.2 0))
    (hξ : ∀ z u, X.xi z u = Fin.cases (α₀ * z 0 + 0) (fun a ↦ α₁ * z a.succ))
    (hη : ∀ z u, X.eta z u = 0 * z 0 + β₁ * u + γ) (hαβ : β₁ = α₀)
    (hgd : ∀ q ∈ S, ∃ dg : ℝ, HasDerivAt g dg q.2.1 ∧
      2 * (β₁ - α₁) * g q.2.1 - (β₁ * q.2.1 + γ) * dg = 0) :
    IsFirstOrderPdeSymmetryOn S X (generalizedEikonalJet1 (fun _ u w ↦ g u * h w)) := by
  rw [isFirstOrderPdeSymmetryOn_iff_jet1]; intro q hq hH
  rw [generalizedEikonalJet1_apply, sub_eq_zero] at hH
  obtain ⟨dg, hdg, halg⟩ := hgd q hq
  rw [prolong1Action_generalizedEikonalJet1_of_hasFDerivAt _
    (hasFDerivAt_mul_uw (q.1 0) q.2.1 (q.2.2 0) hdg (hh q hq).hasDerivAt)]
  have hp := prolong1_diag_affine hξ hη q.1 q.2.1 q.2.2
  have heta0 : X.eta q.1 q.2.1 = β₁ * q.2.1 + γ := by rw [hη]; ring
  subst hαβ
  simp only [hp.1, hp.2, heta0, sub_self, zero_mul, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, coe_fst', coe_snd', smul_eq_mul, mul_zero, zero_add, add_zero]
  rw [hH]; linear_combination h (q.2.2 0) * halg

private lemma isFirstOrderPdeSymmetryOn_diag_mod {n : ℕ} (S : Set (ScalarJet1 (n + 1)))
    (X : ScalarPdeVectorField (n + 1)) (α₀ α₁ β₀ β₁ : ℝ) (F : ℝ → ℝ)
    (hξ : ∀ z u, X.xi z u = Fin.cases (α₀ * z 0 + 0) (fun a ↦ α₁ * z a.succ))
    (hη : ∀ z u, X.eta z u = β₀ * z 0 + β₁ * u + 0)
    (hFd : ∀ q ∈ S, ∃ d : ℝ, HasDerivAt F d (q.2.2 0) ∧
      2 * (β₁ - α₁) * F (q.2.2 0) - (β₀ + (β₁ - α₀) * q.2.2 0) * d = 0) :
    IsFirstOrderPdeSymmetryOn S X (modifiedEikonalJet1 F) := by
  rw [isFirstOrderPdeSymmetryOn_iff_jet1]; intro q hq hH
  rw [modifiedEikonalJet1_apply, sub_eq_zero] at hH
  obtain ⟨d, hd, halg⟩ := hFd q hq
  rw [prolong1Action_modifiedEikonalJet1_of_hasDerivAt _ hd]
  have hp := prolong1_diag_affine hξ hη q.1 q.2.1 q.2.2
  rw [hp.1, hp.2, hH]; exact halg

/-- Case 0–12 spatial translation `∂_{x_a}` is an on-shell symmetry on `S` whenever `F(t, u, u_t)`
is differentiable at every jet in `S`. -/
theorem isFirstOrderPdeSymmetryOn_spaceTrans {n : ℕ} (S : Set (ScalarJet1 (n + 1))) (a : Fin n)
    {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ q ∈ S, DifferentiableAt ℝ (fun r : ℝ × ℝ × ℝ ↦ F r.1 r.2.1 r.2.2)
      (q.1 0, q.2.1, q.2.2 0)) :
    IsFirstOrderPdeSymmetryOn S (spaceTransSymm a) (generalizedEikonalJet1 F) := by
  rw [isFirstOrderPdeSymmetryOn_iff_jet1]; intro q hq _
  rw [prolong1Action_generalizedEikonalJet1_of_hasFDerivAt _ (hF q hq).hasFDerivAt]
  simp [spaceTransSymm]

/-- Case 0–12 spatial rotation `J_{ab} = x_a ∂_{x_b} - x_b ∂_{x_a}` is an on-shell symmetry on `S`
whenever `F(t, u, u_t)` is differentiable at every jet in `S`. -/
theorem isFirstOrderPdeSymmetryOn_spaceRot {n : ℕ} (S : Set (ScalarJet1 (n + 1))) (a b : Fin n)
    {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ q ∈ S, DifferentiableAt ℝ (fun r : ℝ × ℝ × ℝ ↦ F r.1 r.2.1 r.2.2)
      (q.1 0, q.2.1, q.2.2 0)) :
    IsFirstOrderPdeSymmetryOn S (spaceRotSymm a b) (generalizedEikonalJet1 F) := by
  rw [isFirstOrderPdeSymmetryOn_iff_jet1]; intro q hq _
  rw [prolong1Action_generalizedEikonalJet1_of_hasFDerivAt _ (hF q hq).hasFDerivAt]
  have hp := prolong1_lin_swap (X := spaceRotSymm a b) a.succ b.succ 1 (-1)
    (fun z _ ↦ by simp [spaceRotSymm, sub_eq_add_neg, neg_smul]) (fun _ _ ↦ rfl) q
  have h0 : (spaceRotSymm a b).prolong1 q.1 q.2.1 q.2.2 0 = 0 := by
    rw [hp 0]; simp [Fin.succ_ne_zero]
  have hxi0 : (spaceRotSymm a b).xi q.1 q.2.1 0 = 0 := by simp [spaceRotSymm]
  have heta0 : (spaceRotSymm a b).eta q.1 q.2.1 = 0 := rfl
  rw [h0, hxi0, heta0]
  simp_rw [hp, mul_neg, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  have h1 : (∑ c : Fin n, 2 * q.2.2 c.succ *
      (1 * q.2.2 b.succ * (Pi.single c.succ (1 : ℝ) : Fin (n + 1) → ℝ) a.succ)) =
      2 * q.2.2 a.succ * q.2.2 b.succ := by
    rw [Finset.sum_eq_single a (fun c _ hc ↦ by simp [hc]) (by simp)]
    simp only [Pi.single_eq_same, one_mul, mul_one]
  have h2 : (∑ c : Fin n, 2 * q.2.2 c.succ *
      (-1 * q.2.2 a.succ * (Pi.single c.succ (1 : ℝ) : Fin (n + 1) → ℝ) b.succ)) =
      -(2 * q.2.2 a.succ * q.2.2 b.succ) := by
    rw [Finset.sum_eq_single b (fun c _ hc ↦ by simp [hc]) (by simp)]
    simp only [Pi.single_eq_same, mul_one, neg_mul, mul_neg]; ring
  rw [h1, h2]; ring

/-- Cases 2–12 time translation `∂_t` is an on-shell symmetry on `S` when `F` is `t`-independent
and differentiable at every jet in `S`. -/
theorem isFirstOrderPdeSymmetryOn_timeTrans_of_timeIndep {n : ℕ} (S : Set (ScalarJet1 (n + 1)))
    {F : ℝ → ℝ → ℝ}
    (hF : ∀ q ∈ S, DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ F r.1 r.2) (q.2.1, q.2.2 0)) :
    IsFirstOrderPdeSymmetryOn S (timeTransSymm n)
      (generalizedEikonalJet1 (fun _ u w ↦ F u w)) := by
  rw [isFirstOrderPdeSymmetryOn_iff_jet1]; intro q hq _
  have hFc : HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ F r.2.1 r.2.2)
      ((fderiv ℝ (fun s : ℝ × ℝ ↦ F s.1 s.2) (q.2.1, q.2.2 0)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (q.1 0, q.2.1, q.2.2 0) := by
    simpa [Function.comp_def] using (hF q hq).hasFDerivAt.comp
      (q.1 0, q.2.1, q.2.2 0) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt
  rw [prolong1Action_generalizedEikonalJet1_of_hasFDerivAt _ hFc]
  simp [timeTransSymm, Prod.mk_zero_zero]

/-- Cases 4–8 field translation `∂_u` is an on-shell symmetry of `u_a u_a = F(u_t)` on `S`
whenever `F` is differentiable at every `q.2.2 0` for `q ∈ S`. -/
theorem isFirstOrderPdeSymmetryOn_fieldTrans_modifiedEikonalJet1 {n : ℕ}
    (S : Set (ScalarJet1 (n + 1))) {F : ℝ → ℝ}
    (hF : ∀ q ∈ S, DifferentiableAt ℝ F (q.2.2 0)) :
    IsFirstOrderPdeSymmetryOn S (fieldTransSymm n) (modifiedEikonalJet1 F) := by
  rw [isFirstOrderPdeSymmetryOn_iff_jet1]; intro q hq _
  rw [prolong1Action_modifiedEikonalJet1_of_hasDerivAt _ (hF q hq).hasDerivAt]
  simp [fieldTransSymm]

/-- Cases 4–8 scaling `D = t ∂_t + u ∂_u + ∑_a x_a ∂_{x_a}` is an on-shell symmetry of
`u_a u_a = F(u_t)` on `S` whenever `F` is differentiable at every `q.2.2 0` for `q ∈ S`. -/
theorem isFirstOrderPdeSymmetryOn_scaling_modifiedEikonalJet1 {n : ℕ}
    (S : Set (ScalarJet1 (n + 1))) {F : ℝ → ℝ}
    (hF : ∀ q ∈ S, DifferentiableAt ℝ F (q.2.2 0)) :
    IsFirstOrderPdeSymmetryOn S (scalingSymm n) (modifiedEikonalJet1 F) :=
  isFirstOrderPdeSymmetryOn_diag_mod S (scalingSymm n) 1 1 0 1 F
    (fun z _ ↦ by ext i; refine Fin.cases ?_ (fun a ↦ ?_) i <;> simp [scalingSymm])
    (fun _ u ↦ by simp [scalingSymm]) fun q hq ↦ ⟨_, (hF q hq).hasDerivAt, by ring⟩

/-- Case 1 extra symmetry `2 ∂_t - δ ∑_a x_a ∂_{x_a}` for `u_a u_a = exp(δ t) f(u, u_t)` on `S`. -/
theorem isFirstOrderPdeSymmetryOn_case1 {n : ℕ} (S : Set (ScalarJet1 (n + 1))) (δ : ℝ)
    {f : ℝ → ℝ → ℝ}
    (hf : ∀ q ∈ S, DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ f r.1 r.2) (q.2.1, q.2.2 0)) :
    IsFirstOrderPdeSymmetryOn S (case1Symm n δ)
      (generalizedEikonalJet1 (fun t u w ↦ Real.exp (δ * t) * f u w)) := by
  rw [isFirstOrderPdeSymmetryOn_iff_jet1]; intro q hq hH
  rw [generalizedEikonalJet1_apply, sub_eq_zero] at hH
  have hexp : HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ Real.exp (δ * r.1))
      ((δ * Real.exp (δ * q.1 0)) • prodT) (q.1 0, q.2.1, q.2.2 0) := by
    simpa [Function.comp_def, mul_comm] using ((Real.hasDerivAt_exp (δ * q.1 0)).comp (q.1 0)
      (by simpa using (hasDerivAt_id (q.1 0)).const_mul δ)).comp_hasFDerivAt
        (q.1 0, q.2.1, q.2.2 0) prodT.hasFDerivAt
  have hf' : HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ f r.2.1 r.2.2)
      ((fderiv ℝ (fun s : ℝ × ℝ ↦ f s.1 s.2) (q.2.1, q.2.2 0)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (q.1 0, q.2.1, q.2.2 0) := by
    simpa [Function.comp_def] using (hf q hq).hasFDerivAt.comp
      (q.1 0, q.2.1, q.2.2 0) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt
  rw [prolong1Action_generalizedEikonalJet1_of_hasFDerivAt _ (hexp.fun_mul hf')]
  have hp := prolong1_diag_affine (X := case1Symm n δ) (α₀ := 0) (c₀ := 2) (α₁ := -δ)
    (β₀ := 0) (β₁ := 0) (γ := 0)
    (fun z _ ↦ by simp [case1Symm]) (fun _ _ ↦ by simp [case1Symm]) q.1 q.2.1 q.2.2
  have hxi0 : (case1Symm n δ).xi q.1 q.2.1 0 = 2 := by simp [case1Symm]
  have heta0 : (case1Symm n δ).eta q.1 q.2.1 = 0 := rfl
  simp only [hp.1, hp.2, hxi0, heta0, zero_sub, zero_add, sub_neg_eq_add, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, coe_fst', coe_snd', smul_eq_mul, mul_zero, Prod.mk_zero_zero,
    map_zero]
  rw [hH]; ring

/-- Case 2 extra symmetry `2 ∂_u - ∑_a x_a ∂_{x_a}` for `u_a u_a = exp(u) h(u_t)` on `S`. -/
theorem isFirstOrderPdeSymmetryOn_case2 {n : ℕ} (S : Set (ScalarJet1 (n + 1))) {h : ℝ → ℝ}
    (hh : ∀ q ∈ S, DifferentiableAt ℝ h (q.2.2 0)) :
    IsFirstOrderPdeSymmetryOn S (case2Symm n)
      (generalizedEikonalJet1 (fun _ u w ↦ Real.exp u * h w)) :=
  isFirstOrderPdeSymmetryOn_diag_uw S (case2Symm n) 0 (-1) 0 2 Real.exp h hh
    (fun z _ ↦ by simp [case2Symm]) (fun _ _ ↦ by simp [case2Symm]) rfl
    fun q _ ↦ ⟨Real.exp q.2.1, Real.hasDerivAt_exp q.2.1, by ring⟩

/-- Case 3 extra symmetry `2 t ∂_t + 2 u ∂_u + δ ∑_a x_a ∂_{x_a}` for
`u_a u_a = |u|^{2 - δ} h(u_t)` on any `S ⊆ {q | q.2.1 ≠ 0}` where `h` is differentiable. -/
theorem isFirstOrderPdeSymmetryOn_case3 {n : ℕ} (S : Set (ScalarJet1 (n + 1)))
    (hS : ∀ q ∈ S, q.2.1 ≠ 0) (δ : ℝ) {h : ℝ → ℝ}
    (hh : ∀ q ∈ S, DifferentiableAt ℝ h (q.2.2 0)) :
    IsFirstOrderPdeSymmetryOn S (case3Symm n δ)
      (generalizedEikonalJet1 (fun _ u w ↦ |u| ^ (2 - δ) * h w)) := by
  refine isFirstOrderPdeSymmetryOn_diag_uw S (case3Symm n δ) 2 δ 2 0 (fun u ↦ |u| ^ (2 - δ)) h hh
    (fun z _ ↦ by simp [case3Symm]) (fun _ u ↦ by simp [case3Symm]) rfl fun q hq ↦ ?_
  exact ⟨(2 - δ) * |q.2.1| ^ (2 - δ) * q.2.1⁻¹, hasDerivAt_abs_rpow (2 - δ) (hS q hq),
    by field_simp [hS q hq]; ring⟩

/-- Case 5 extra symmetry `∑_a x_a ∂_{x_a} - 2 t ∂_u` for `u_a u_a = exp(u_t)`. -/
theorem isFirstOrderPdeSymmetryOn_case5 {n : ℕ} :
    IsFirstOrderPdeSymmetryOn Set.univ (case5Symm n) (modifiedEikonalJet1 Real.exp) :=
  isFirstOrderPdeSymmetryOn_diag_mod Set.univ (case5Symm n) 0 1 (-2) 0 Real.exp
    (fun z _ ↦ by simp [case5Symm]) (fun z _ ↦ by simp [case5Symm])
    fun q _ ↦ ⟨Real.exp (q.2.2 0), Real.hasDerivAt_exp (q.2.2 0), by ring⟩

/-- Case 6 extra symmetry `(β - 2) ∑_a x_a ∂_{x_a} - 2 u ∂_u` for `u_a u_a = |u_t|^β` on
`{q | q.2.2 0 ≠ 0}`. -/
theorem isFirstOrderPdeSymmetryOn_case6 {n : ℕ} (β : ℝ) :
    IsFirstOrderPdeSymmetryOn {q : ScalarJet1 (n + 1) | q.2.2 0 ≠ 0} (case6Symm n β)
      (modifiedEikonalJet1 (fun w ↦ |w| ^ β)) := by
  refine isFirstOrderPdeSymmetryOn_diag_mod _ (case6Symm n β) 0 (β - 2) 0 (-2)
    (fun w ↦ |w| ^ β) (fun z _ ↦ by simp [case6Symm]) (fun _ u ↦ by simp [case6Symm])
    fun q hq ↦ ?_
  rw [Set.mem_ofPred_eq] at hq
  exact ⟨β * |q.2.2 0| ^ β * (q.2.2 0)⁻¹, hasDerivAt_abs_rpow β hq, by field_simp [hq]; ring⟩

private lemma case7MinkowskiMetric_sq (μ : Fin 4) :
    case7MinkowskiMetric μ * case7MinkowskiMetric μ = 1 := by
  refine Fin.cases ?_ (fun _ ↦ ?_) μ <;> simp [case7MinkowskiMetric]

private def case7Term (c : Fin 4 → ℝ → ℝ) (b : Fin 4 → Fin 4 → ℝ → ℝ) (d : ℝ → ℝ)
    (q : ScalarJet1 4) (i m : Fin 4) : ℝ :=
  2 * (case7MinkowskiMetric i * c i q.2.1) * q.1 m +
    2 * (∑ μ : Fin 4, case7MinkowskiMetric μ * c μ q.2.1 * q.1 μ) *
      (Pi.single i (1 : ℝ) : Fin 4 → ℝ) m -
    c m q.2.1 * (2 * case7MinkowskiMetric i * q.1 i) +
    case7MinkowskiMetric i * b i m q.2.1 + d q.2.1 * (Pi.single i (1 : ℝ) : Fin 4 → ℝ) m

private lemma case7_prolong1 {c : Fin 4 → ℝ → ℝ} {b : Fin 4 → Fin 4 → ℝ → ℝ}
    {d : ℝ → ℝ} {a : Fin 4 → ℝ → ℝ} {η : ℝ → ℝ}
    (hc : ∀ μ, Differentiable ℝ (c μ)) (hb : ∀ μ κ, Differentiable ℝ (b μ κ))
    (hd : Differentiable ℝ d) (ha : ∀ κ, Differentiable ℝ (a κ)) (hη : Differentiable ℝ η)
    (q : ScalarJet1 4) :
    ∃ ucoeff : ℝ, ∀ i : Fin 4,
      (case7Symm c b d a η).prolong1 q.1 q.2.1 q.2.2 i =
        q.2.2 i * ucoeff - ∑ m : Fin 4, q.2.2 m * case7Term c b d q i m := by
  let X := case7Symm c b d a η
  have hfn : ∀ (g : ℝ → ℝ), Differentiable ℝ g → HasFDerivAt (fun p : (Fin 4 → ℝ) × ℝ ↦ g p.2)
      (deriv g q.2.1 • πu 4) (q.1, q.2.1) := fun g hg ↦
    (hg q.2.1).hasDerivAt.comp_hasFDerivAt (q.1, q.2.1) (πu 4).hasFDerivAt
  have hηf := hfn η hη
  have hξf : ∀ m, ∃ L : (Fin 4 → ℝ) × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun p : (Fin 4 → ℝ) × ℝ ↦ X.xi p.1 p.2 m) L (q.1, q.2.1) ∧
      ∀ i : Fin 4, L (Pi.single i 1, 0) = case7Term c b d q i m := fun m ↦ by
    have hs1 := ((HasFDerivAt.fun_sum (u := Finset.univ) fun μ _ ↦
      ((hfn (c μ) (hc μ)).const_mul (case7MinkowskiMetric μ)).fun_mul
        (πz μ).hasFDerivAt).const_mul 2).fun_mul (πz m).hasFDerivAt
    have hs2 := (hfn (c m) (hc m)).fun_mul (HasFDerivAt.fun_sum (u := Finset.univ) fun μ _ ↦
      (hasFDerivAt_sq (πz μ) (q.1, q.2.1)).const_mul (case7MinkowskiMetric μ))
    have hs3 := HasFDerivAt.fun_sum (u := Finset.univ) fun μ _ ↦
      ((hfn (b μ m) (hb μ m)).const_mul (case7MinkowskiMetric μ)).fun_mul (πz μ).hasFDerivAt
    refine ⟨_, (((hs1.fun_sub hs2).fun_add hs3).fun_add
      ((hfn d hd).fun_mul (πz m).hasFDerivAt)).fun_add (hfn (a m) (ha m)), fun i ↦ ?_⟩
    simp only [case7Term, add_apply, sub_apply, sum_apply, smul_apply, smul_eq_mul,
      πz_single, πu_single, mul_zero, add_zero, Pi.single_apply, mul_ite, mul_one]
    simp; ring
  choose Lξ hξ hL using hξf
  refine ⟨deriv η q.2.1 - ∑ m : Fin 4, q.2.2 m * Lξ m (0, 1), fun i ↦ ?_⟩
  rw [prolong1_of_hasFDerivAt X q.2.2 i hηf hξ]
  simp only [hL, smul_apply, smul_eq_mul, πu_unit, πu_single, mul_zero, zero_add, mul_one]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hsum : (∑ x : Fin 4, q.2.2 x * (q.2.2 i * Lξ x (0, 1))) =
      q.2.2 i * ∑ x : Fin 4, q.2.2 x * Lξ x (0, 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

/-- **Repaired Case 7 symmetry**: in `(1 + 3)` dimensions, `case7Symm c b d a η` is an on-shell
symmetry of `u_a u_a = u_t^2` for arbitrary differentiable `c, b, d, a, η` provided `b^{μκ}(u)` is
skew-symmetric (`b^{μκ}(u) = -b^{κμ}(u)`). -/
theorem isFirstOrderPdeSymmetryOn_case7
    {c : Fin 4 → ℝ → ℝ} {b : Fin 4 → Fin 4 → ℝ → ℝ} {d : ℝ → ℝ}
    {a : Fin 4 → ℝ → ℝ} {η : ℝ → ℝ}
    (hc : ∀ μ, Differentiable ℝ (c μ)) (hb : ∀ μ κ, Differentiable ℝ (b μ κ))
    (hd : Differentiable ℝ d) (ha : ∀ κ, Differentiable ℝ (a κ)) (hη : Differentiable ℝ η)
    (hbskew : ∀ u μ κ, b μ κ u = -b κ μ u) :
    IsFirstOrderPdeSymmetryOn Set.univ (case7Symm c b d a η)
      (modifiedEikonalJet1 (fun q ↦ q ^ 2)) := by
  rw [isFirstOrderPdeSymmetryOn_iff_jet1]; intro q _ hH
  rw [modifiedEikonalJet1_apply, sub_eq_zero] at hH
  rw [prolong1Action_modifiedEikonalJet1_of_hasDerivAt _
    (by simpa using hasDerivAt_pow 2 (q.2.2 0))]
  have hm0 : case7MinkowskiMetric 0 = 1 := rfl
  have hms : ∀ k : Fin 3, case7MinkowskiMetric k.succ = -1 := fun _ ↦ rfl
  have hnull : (∑ μ : Fin 4, case7MinkowskiMetric μ * q.2.2 μ ^ 2) = 0 := by
    rw [Fin.sum_univ_succ, hm0]; simp_rw [hms, neg_one_mul, Finset.sum_neg_distrib]; linarith [hH]
  let X := case7Symm c b d a η
  have hsum_eq : (∑ k : Fin 3, 2 * q.2.2 k.succ * X.prolong1 q.1 q.2.1 q.2.2 k.succ) -
      X.prolong1 q.1 q.2.1 q.2.2 0 * (2 * q.2.2 0) =
      -2 * ∑ i : Fin 4, case7MinkowskiMetric i * q.2.2 i * X.prolong1 q.1 q.2.1 q.2.2 i := by
    have hneg : (-2 * ∑ k : Fin 3, -1 * q.2.2 k.succ * X.prolong1 q.1 q.2.1 q.2.2 k.succ) =
        ∑ k : Fin 3, 2 * q.2.2 k.succ * X.prolong1 q.1 q.2.1 q.2.2 k.succ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Fin.sum_univ_succ (f := fun i ↦ case7MinkowskiMetric i * q.2.2 i *
      X.prolong1 q.1 q.2.1 q.2.2 i), hm0]
    simp_rw [hms]; rw [mul_add, hneg]; ring
  rw [hsum_eq]; obtain ⟨ucoeff, hp⟩ := case7_prolong1 hc hb hd ha hη q
  have hb0 := sum_skew_eq_zero (fun i m ↦ b i m q.2.1 * (q.2.2 i * q.2.2 m)) fun i m ↦ by
    rw [hbskew q.2.1 i m]; ring
  have hc0 := sum_skew_eq_zero (fun i m ↦ c i q.2.1 * q.2.2 i * (q.1 m * q.2.2 m) -
    q.1 i * q.2.2 i * (c m q.2.1 * q.2.2 m)) fun _ _ ↦ by ring
  have hbig : (∑ i : Fin 4, case7MinkowskiMetric i * q.2.2 i *
      X.prolong1 q.1 q.2.1 q.2.2 i) = 0 := by
    dsimp only [X]; simp_rw [hp, mul_sub, Finset.sum_sub_distrib]
    have ht1 : (∑ i : Fin 4, case7MinkowskiMetric i * q.2.2 i * (q.2.2 i * ucoeff)) = 0 := by
      have he : (∑ i : Fin 4, case7MinkowskiMetric i * q.2.2 i * (q.2.2 i * ucoeff)) =
          (∑ i : Fin 4, case7MinkowskiMetric i * q.2.2 i ^ 2) * ucoeff := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [he, hnull, zero_mul]
    rw [ht1, zero_sub, neg_eq_zero]
    let D := 2 * (∑ μ : Fin 4, case7MinkowskiMetric μ * c μ q.2.1 * q.1 μ) + d q.2.1
    have houter : ∀ i : Fin 4, (case7MinkowskiMetric i * q.2.2 i *
        ∑ m : Fin 4, q.2.2 m * case7Term c b d q i m) =
        2 * (∑ m : Fin 4, (c i q.2.1 * q.2.2 i * (q.1 m * q.2.2 m) -
            q.1 i * q.2.2 i * (c m q.2.1 * q.2.2 m))) +
        D * (case7MinkowskiMetric i * q.2.2 i ^ 2) +
        ∑ m : Fin 4, b i m q.2.1 * (q.2.2 i * q.2.2 m) := fun i ↦ by
      have hdiag : D * (case7MinkowskiMetric i * q.2.2 i ^ 2) = ∑ m : Fin 4,
          case7MinkowskiMetric i * q.2.2 i * (q.2.2 m * (D * (Pi.single i 1 : Fin 4 → ℝ) m)) := by
        rw [Finset.sum_eq_single i (fun m _ hm ↦ by simp [hm]) (by simp)]
        simp only [Pi.single_eq_same, mul_one]; ring
      have hm : ∀ m, case7MinkowskiMetric i * q.2.2 i * (q.2.2 m * case7Term c b d q i m) =
          2 * (c i q.2.1 * q.2.2 i * (q.1 m * q.2.2 m) - q.1 i * q.2.2 i * (c m q.2.1 * q.2.2 m))
            + case7MinkowskiMetric i * q.2.2 i * (q.2.2 m * (D * (Pi.single i 1 : Fin 4 → ℝ) m))
            + b i m q.2.1 * (q.2.2 i * q.2.2 m) := fun m ↦ by
        have heq : case7MinkowskiMetric i * q.2.2 i * (q.2.2 m * case7Term c b d q i m) =
            (case7MinkowskiMetric i * case7MinkowskiMetric i) *
              (2 * (c i q.2.1 * q.2.2 i * (q.1 m * q.2.2 m) -
                q.1 i * q.2.2 i * (c m q.2.1 * q.2.2 m)) + b i m q.2.1 * (q.2.2 i * q.2.2 m)) +
              case7MinkowskiMetric i * q.2.2 i *
                (q.2.2 m * (D * (Pi.single i 1 : Fin 4 → ℝ) m)) := by
          simp only [case7Term, D]; ring
        rw [heq, case7MinkowskiMetric_sq i, one_mul]; ring
      rw [Finset.mul_sum, Finset.sum_congr rfl fun m _ ↦ hm m, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← hdiag]
    simp_rw [houter, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, hc0, hb0, show (∑ i : Fin 4, D * (case7MinkowskiMetric i * q.2.2 i ^ 2))
      = D * ∑ i : Fin 4, case7MinkowskiMetric i * q.2.2 i ^ 2 from (Finset.mul_sum ..).symm,
      hnull]; ring
  rw [hbig, mul_zero]

/-- **Case 7 erratum counterexample**: without skew-symmetry of `b^{μκ}(u)`, choosing `b^{00} = 1`
and all other coefficients `0` yields `t ∂_t`, which fails to preserve `u_a u_a = u_t^2`. -/
theorem case7_unconstrained_b_not_symmetry :
    ¬ IsFirstOrderPdeSymmetryOn Set.univ
      (case7Symm 0 (fun μ κ _ ↦ if μ = 0 ∧ κ = 0 then 1 else 0) 0 0 0)
      (modifiedEikonalJet1 (fun q ↦ q ^ 2)) := by
  rw [isFirstOrderPdeSymmetryOn_iff_jet1]; intro h
  let X := case7Symm 0 (fun μ κ _ ↦ if μ = 0 ∧ κ = 0 then 1 else 0) 0 0 0
  let q : ScalarJet1 4 := (0, 0, Pi.single 0 (1 : ℝ) + Pi.single 1 (1 : ℝ))
  have hH : modifiedEikonalJet1 (fun w ↦ w ^ 2) q = 0 := by
    rw [modifiedEikonalJet1_apply]; simp [q, Fin.sum_univ_three]
  have h0 := h q (Set.mem_univ _) hH
  rw [prolong1Action_modifiedEikonalJet1_of_hasDerivAt _
    (by simpa using hasDerivAt_pow 2 (q.2.2 0))] at h0
  have hp := prolong1_diag_affine (X := X) (α₀ := 1) (c₀ := 0) (α₁ := 0)
    (β₀ := 0) (β₁ := 0) (γ := 0)
    (fun z _ ↦ by
      ext m; rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨a, rfl⟩ <;>
        simp [X, case7Symm, case7MinkowskiMetric, Fin.sum_univ_four])
    (fun _ _ ↦ by simp [X, case7Symm]) q.1 q.2.1 q.2.2
  change (∑ a : Fin 3, 2 * q.2.2 a.succ * X.prolong1 q.1 q.2.1 q.2.2 a.succ) -
      X.prolong1 q.1 q.2.1 q.2.2 0 * (2 * q.2.2 0) = 0 at h0
  rw [hp.2, hp.1] at h0; simp [q] at h0

private lemma prolong1Action_case8 {n : ℕ} (X : ScalarPdeVectorField (n + 1))
    (ε₁ ε₂ : ℝ) (q : ScalarJet1 (n + 1)) :
    prolong1Action X (generalizedEikonalJet1 (fun _ _ w ↦ ε₂ * w ^ 2 + ε₁)) q =
      (∑ b : Fin n, 2 * q.2.2 b.succ * X.prolong1 q.1 q.2.1 q.2.2 b.succ) -
        2 * ε₂ * q.2.2 0 * X.prolong1 q.1 q.2.1 q.2.2 0 := by
  have hd : HasDerivAt (fun x : ℝ ↦ ε₂ * x ^ 2 + ε₁) (2 * ε₂ * q.2.2 0) (q.2.2 0) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      ((hasDerivAt_pow 2 (q.2.2 0)).const_mul ε₂).add_const ε₁
  have hF : HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ ε₂ * r.2.2 ^ 2 + ε₁)
      ((2 * ε₂ * q.2.2 0) • prodW) (q.1 0, q.2.1, q.2.2 0) := by
    simpa [Function.comp_def] using hd.comp_hasFDerivAt (q.1 0, q.2.1, q.2.2 0) prodW.hasFDerivAt
  rw [prolong1Action_generalizedEikonalJet1_of_hasFDerivAt X hF]; simp; ring

private def case8SqFDeriv {n : ℕ} (ε₁ ε₂ : ℝ) (z : Fin (n + 1) → ℝ) (u : ℝ) :
    (Fin (n + 1) → ℝ) × ℝ →L[ℝ] ℝ :=
  (∑ a : Fin n, (2 * z a.succ) • πz a.succ) - (2 * ε₁ * u) • πu (n + 1) - (2 * ε₂ * z 0) • πz 0

private lemma hasFDerivAt_case8MinkowskiSq {n : ℕ} (ε₁ ε₂ : ℝ) (z : Fin (n + 1) → ℝ) (u : ℝ) :
    HasFDerivAt (fun r : (Fin (n + 1) → ℝ) × ℝ ↦ case8MinkowskiSq ε₁ ε₂ r.1 r.2)
      (case8SqFDeriv ε₁ ε₂ z u) (z, u) :=
  ((HasFDerivAt.fun_sum fun a _ ↦ hasFDerivAt_sq (πz a.succ) (z, u)).fun_sub
    (((hasFDerivAt_sq (πu (n + 1)) (z, u)).const_mul ε₁).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by
        simp only [smul_apply, smul_eq_mul, πu, coe_snd']; ring))).fun_sub
    (((hasFDerivAt_sq (πz 0) (z, u)).const_mul ε₂).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by
        simp only [smul_apply, smul_eq_mul, πz, ContinuousLinearMap.comp_apply, coe_fst',
          proj_apply]; ring))

private lemma case8SqFDeriv_eval {n : ℕ} (ε₁ ε₂ : ℝ) (z : Fin (n + 1) → ℝ) (u : ℝ) :
    case8SqFDeriv ε₁ ε₂ z u (0, 1) = -2 * ε₁ * u ∧
      case8SqFDeriv ε₁ ε₂ z u (Pi.single 0 1, 0) = -2 * ε₂ * z 0 ∧
      ∀ c : Fin n, case8SqFDeriv ε₁ ε₂ z u (Pi.single c.succ 1, 0) = 2 * z c.succ := by
  refine ⟨by simp [case8SqFDeriv, πz, πu], by simp [case8SqFDeriv, πz, πu], fun c ↦ ?_⟩
  simp only [case8SqFDeriv, sub_apply, sum_apply, smul_apply, smul_eq_mul, πz_single, πu_single,
    Pi.single_apply, Fin.succ_inj, (Fin.succ_ne_zero c).symm, ↓reduceIte, mul_zero, sub_zero]
  rw [Finset.sum_eq_single c (fun a _ ha ↦ by simp [ha]) (by simp)]; simp only [↓reduceIte, mul_one]

private lemma case8_u_coord_symm {n : ℕ} {X : ScalarPdeVectorField (n + 1)}
    {ε₁ ε₂ α : ℝ} (k : Fin (n + 1))
    (hξ : ∀ z u, X.xi z u = u • Pi.single k 1) (hη : ∀ z u, X.eta z u = α * z k)
    (h0 : ∀ q : ScalarJet1 (n + 1),
      α * (∑ b : Fin n, q.2.2 b.succ * (Pi.single b.succ (1 : ℝ) : Fin (n + 1) → ℝ) k) -
        ε₂ * α * q.2.2 0 * (Pi.single 0 (1 : ℝ) : Fin (n + 1) → ℝ) k - ε₁ * q.2.2 k = 0) :
    IsFirstOrderPdeSymmetryOn Set.univ X
      (generalizedEikonalJet1 (fun _ _ w ↦ ε₂ * w ^ 2 + ε₁)) := by
  rw [isFirstOrderPdeSymmetryOn_iff_jet1]; intro q _ hH
  rw [generalizedEikonalJet1_apply, sub_eq_zero] at hH; rw [prolong1Action_case8]
  have hηf : HasFDerivAt (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ X.eta p.1 p.2) (α • πz k)
      (q.1, q.2.1) := by simp_rw [hη]; exact (πz k).hasFDerivAt.const_mul α
  have hξf : ∀ m, HasFDerivAt (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ X.xi p.1 p.2 m)
      ((Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ) m • πu (n + 1)) (q.1, q.2.1) := fun m ↦ by
    have hfun : (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ X.xi p.1 p.2 m) =
        fun p ↦ (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ) m * p.2 :=
      funext fun p ↦ by simp only [hξ, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hfun]; exact (πu (n + 1)).hasFDerivAt.const_mul _
  have hp : ∀ i : Fin (n + 1), X.prolong1 q.1 q.2.1 q.2.2 i =
      α * (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) k - q.2.2 k * q.2.2 i := fun i ↦ by
    rw [prolong1_of_hasFDerivAt X q.2.2 i hηf hξf]
    simp only [smul_apply, smul_eq_mul, πz_single, πz_unit, πu_single, πu_unit, mul_zero, zero_add]
    rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [hm]) (by simp)]
    simp only [Pi.single_eq_same, mul_one, add_zero, Pi.single_apply]
  simp_rw [hp, mul_sub, Finset.sum_sub_distrib]
  have hsum : (∑ b : Fin n, 2 * q.2.2 b.succ * (q.2.2 k * q.2.2 b.succ)) =
      2 * q.2.2 k * ∑ b : Fin n, q.2.2 b.succ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hα : (∑ b : Fin n, 2 * q.2.2 b.succ *
      (α * (Pi.single b.succ (1 : ℝ) : Fin (n + 1) → ℝ) k)) =
      2 * (α * ∑ b : Fin n, q.2.2 b.succ *
        (Pi.single b.succ (1 : ℝ) : Fin (n + 1) → ℝ) k) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, hα, hH]; linear_combination 2 * h0 q

/-- Case 8 symmetry `J_{ua} = u ∂_{x_a} + ε_1 x_a ∂_u` for `u_a u_a = ε_2 u_t^2 + ε_1`. -/
theorem isFirstOrderPdeSymmetryOn_case8_Jua {n : ℕ} (ε₁ ε₂ : ℝ) (a : Fin n) :
    IsFirstOrderPdeSymmetryOn Set.univ (case8JuaSymm ε₁ a)
      (generalizedEikonalJet1 (fun _ _ w ↦ ε₂ * w ^ 2 + ε₁)) :=
  case8_u_coord_symm a.succ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun q ↦ by
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp only [Pi.single_eq_same, mul_one, Pi.single_eq_of_ne (Fin.succ_ne_zero a), mul_zero,
      sub_zero, sub_self]

/-- Case 8 symmetry `J_{ta} = t ∂_{x_a} + ε_2 x_a ∂_t` for `u_a u_a = ε_2 u_t^2 + ε_1`. -/
theorem isFirstOrderPdeSymmetryOn_case8_Jta {n : ℕ} (ε₁ ε₂ : ℝ) (a : Fin n) :
    IsFirstOrderPdeSymmetryOn Set.univ (case8JtaSymm ε₂ a)
      (generalizedEikonalJet1 (fun _ _ w ↦ ε₂ * w ^ 2 + ε₁)) := by
  rw [isFirstOrderPdeSymmetryOn_iff_jet1]; intro q _ _; rw [prolong1Action_case8]
  have hp := prolong1_lin_swap (X := case8JtaSymm ε₂ a) 0 a.succ 1 ε₂
    (fun _ _ ↦ by simp [case8JtaSymm]) (fun _ _ ↦ rfl) q
  simp_rw [hp]
  rw [Finset.sum_eq_single a (fun c _ hc ↦ by simp [hc.symm, (Fin.succ_ne_zero c).symm])
    (by simp)]
  simp only [Pi.single_eq_same, mul_one, Pi.single_eq_of_ne (Fin.succ_ne_zero a).symm,
    Pi.single_eq_of_ne (Fin.succ_ne_zero a), mul_zero, zero_add, add_zero, one_mul]; ring

/-- Case 8 symmetry `J_{ut} = u ∂_t - ε_1 ε_2 t ∂_u` for `u_a u_a = ε_2 u_t^2 + ε_1`. -/
theorem isFirstOrderPdeSymmetryOn_case8_Jut {n : ℕ} {ε₁ ε₂ : ℝ} (hε₂ : ε₂ ^ 2 = 1) :
    IsFirstOrderPdeSymmetryOn Set.univ (case8JutSymm n ε₁ ε₂)
      (generalizedEikonalJet1 (fun _ _ w ↦ ε₂ * w ^ 2 + ε₁)) :=
  case8_u_coord_symm 0 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun q ↦ by
    simp only [Pi.single_apply, (Fin.succ_ne_zero _).symm, ↓reduceIte, mul_zero,
      Finset.sum_const_zero, mul_one]
    linear_combination ε₁ * q.2.2 0 * hε₂

private lemma case8_Kcoord_symm {n : ℕ} {X : ScalarPdeVectorField (n + 1)} {ε₁ ε₂ : ℝ}
    (c₀ : ℝ) (k : Fin (n + 1))
    (hξ : ∀ z u, X.xi z u = (2 * z k) • z + (c₀ * case8MinkowskiSq ε₁ ε₂ z u) • Pi.single k 1)
    (hη : ∀ z u, X.eta z u = 2 * z k * u)
    (h0 : ∀ q : ScalarJet1 (n + 1), (∑ b : Fin n, q.2.2 b.succ ^ 2) = ε₂ * q.2.2 0 ^ 2 + ε₁ →
      let s0 := ∑ b : Fin n, q.2.2 b.succ * (Pi.single b.succ (1 : ℝ) : Fin (n + 1) → ℝ) k
      let t0 := (Pi.single 0 (1 : ℝ) : Fin (n + 1) → ℝ) k
      let D := q.2.1 - (q.2.2 0 * q.1 0 + ∑ b : Fin n, q.2.2 b.succ * q.1 b.succ)
      4 * D * (s0 - ε₂ * q.2.2 0 * t0) -
        4 * c₀ * q.2.2 k * (∑ b : Fin n, q.2.2 b.succ * q.1 b.succ) +
        4 * c₀ * ε₁ * q.2.1 * q.2.2 k * (ε₂ * q.2.2 0 ^ 2 + ε₁) -
        4 * ε₂ * c₀ * q.2.2 0 * q.2.2 k * (ε₂ * q.1 0 + ε₁ * q.2.1 * q.2.2 0) = 0) :
    IsFirstOrderPdeSymmetryOn Set.univ X
      (generalizedEikonalJet1 (fun _ _ w ↦ ε₂ * w ^ 2 + ε₁)) := by
  rw [isFirstOrderPdeSymmetryOn_iff_jet1]; intro q _ hH
  rw [generalizedEikonalJet1_apply, sub_eq_zero] at hH; rw [prolong1Action_case8]
  have hηf : HasFDerivAt (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ X.eta p.1 p.2)
      ((2 * q.2.1) • πz k + (2 * q.1 k) • πu (n + 1)) (q.1, q.2.1) := by
    simp_rw [hη]
    exact (((πz k).hasFDerivAt (x := (q.1, q.2.1)).const_mul 2).fun_mul
      ((πu (n + 1)).hasFDerivAt (x := (q.1, q.2.1)))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp only [add_apply, smul_apply, smul_eq_mul, πz, πu,
        ContinuousLinearMap.comp_apply, coe_fst', coe_snd', proj_apply]; ring)
  have hξf : ∀ m, HasFDerivAt (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ X.xi p.1 p.2 m)
      (((2 * q.1 k) • πz m + (2 * q.1 m) • πz k) +
        (c₀ * (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ) m) •
          case8SqFDeriv ε₁ ε₂ q.1 q.2.1) (q.1, q.2.1) := fun m ↦ by
    have hfun : (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ X.xi p.1 p.2 m) = fun p ↦ (2 * p.1 k) * p.1 m +
        (c₀ * case8MinkowskiSq ε₁ ε₂ p.1 p.2) * (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ) m :=
      funext fun p ↦ by simp [hξ]
    rw [hfun]
    have h1 := ((πz k).hasFDerivAt (x := (q.1, q.2.1)).const_mul 2).fun_mul
      ((πz m).hasFDerivAt (x := (q.1, q.2.1)))
    have h2 := ((hasFDerivAt_case8MinkowskiSq ε₁ ε₂ q.1 q.2.1).const_mul c₀).mul_const
      ((Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ) m)
    exact (h1.fun_add h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp only [add_apply, smul_apply, smul_eq_mul, πz, ContinuousLinearMap.comp_apply,
        coe_fst', proj_apply]; ring)
  have hp : ∀ i : Fin (n + 1), X.prolong1 q.1 q.2.1 q.2.2 i =
      2 * q.2.1 * (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) k -
        2 * (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) k * (∑ m : Fin (n + 1), q.2.2 m * q.1 m) -
        c₀ * q.2.2 k * (case8SqFDeriv ε₁ ε₂ q.1 q.2.1 (Pi.single i 1, 0) +
          q.2.2 i * case8SqFDeriv ε₁ ε₂ q.1 q.2.1 (0, 1)) := fun i ↦ by
    rw [prolong1_of_hasFDerivAt X q.2.2 i hηf hξf]
    simp only [add_apply, smul_apply, smul_eq_mul, πz_single, πz_unit, πu_single, πu_unit,
      mul_zero, zero_add, add_zero]
    have hm : ∀ m, q.2.2 m * ((2 * q.1 k * (Pi.single i 1 : Fin (n + 1) → ℝ) m +
        2 * q.1 m * (Pi.single i 1 : Fin (n + 1) → ℝ) k + c₀ * (Pi.single k 1 : Fin (n + 1) → ℝ) m
          * case8SqFDeriv ε₁ ε₂ q.1 q.2.1 (Pi.single i 1, 0)) +
        q.2.2 i * (c₀ * (Pi.single k 1 : Fin (n + 1) → ℝ) m *
          case8SqFDeriv ε₁ ε₂ q.1 q.2.1 (0, 1))) =
        q.2.2 m * ((Pi.single i 1 : Fin (n + 1) → ℝ) m * (2 * q.1 k)) +
          q.2.2 m * q.1 m * (2 * (Pi.single i 1 : Fin (n + 1) → ℝ) k) +
          q.2.2 m * ((Pi.single k 1 : Fin (n + 1) → ℝ) m * (c₀ * (case8SqFDeriv ε₁ ε₂ q.1 q.2.1
            (Pi.single i 1, 0) + q.2.2 i * case8SqFDeriv ε₁ ε₂ q.1 q.2.1 (0, 1)))) :=
      fun _ ↦ by ring
    rw [Finset.sum_congr rfl fun m _ ↦ hm m, Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_mul_single_mul, sum_mul_single_mul, ← Finset.sum_mul]; ring
  obtain ⟨evU, ev0, evS⟩ := case8SqFDeriv_eval ε₁ ε₂ q.1 q.2.1
  let D := q.2.1 - (q.2.2 0 * q.1 0 + ∑ b : Fin n, q.2.2 b.succ * q.1 b.succ)
  have hsum : (∑ c : Fin n, 2 * q.2.2 c.succ * X.prolong1 q.1 q.2.1 q.2.2 c.succ) =
      4 * D * (∑ b : Fin n, q.2.2 b.succ * (Pi.single b.succ (1 : ℝ) : Fin (n + 1) → ℝ) k) -
      4 * c₀ * q.2.2 k * (∑ b : Fin n, q.2.2 b.succ * q.1 b.succ) +
      4 * c₀ * ε₁ * q.2.1 * q.2.2 k * (∑ b : Fin n, q.2.2 b.succ ^ 2) := by
    have hsplit : ∀ c : Fin n, 2 * q.2.2 c.succ * X.prolong1 q.1 q.2.1 q.2.2 c.succ =
        4 * D * (q.2.2 c.succ * (Pi.single c.succ (1 : ℝ) : Fin (n + 1) → ℝ) k) -
        4 * c₀ * q.2.2 k * (q.2.2 c.succ * q.1 c.succ) +
        4 * c₀ * ε₁ * q.2.1 * q.2.2 k * q.2.2 c.succ ^ 2 := fun c ↦ by
      rw [hp c.succ, evS c, evU, Fin.sum_univ_succ (f := fun m ↦ q.2.2 m * q.1 m)]
      dsimp [D]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum, hp 0, ev0, evU, hH, Fin.sum_univ_succ (f := fun m ↦ q.2.2 m * q.1 m)]
  have hid : (4 * D * ∑ b : Fin n, q.2.2 b.succ * (Pi.single b.succ 1 : Fin (n + 1) → ℝ) k -
      4 * c₀ * q.2.2 k * ∑ b : Fin n, q.2.2 b.succ * q.1 b.succ +
      4 * c₀ * ε₁ * q.2.1 * q.2.2 k * (ε₂ * q.2.2 0 ^ 2 + ε₁) -
      2 * ε₂ * q.2.2 0 * (2 * q.2.1 * (Pi.single 0 1 : Fin (n + 1) → ℝ) k -
        2 * (Pi.single 0 1 : Fin (n + 1) → ℝ) k *
          (q.2.2 0 * q.1 0 + ∑ b : Fin n, q.2.2 b.succ * q.1 b.succ) -
        c₀ * q.2.2 k * (-2 * ε₂ * q.1 0 + q.2.2 0 * (-2 * ε₁ * q.2.1)))) =
      4 * D * ((∑ b : Fin n, q.2.2 b.succ * (Pi.single b.succ 1 : Fin (n + 1) → ℝ) k) -
        ε₂ * q.2.2 0 * (Pi.single 0 1 : Fin (n + 1) → ℝ) k) -
        4 * c₀ * q.2.2 k * (∑ b : Fin n, q.2.2 b.succ * q.1 b.succ) +
        4 * c₀ * ε₁ * q.2.1 * q.2.2 k * (ε₂ * q.2.2 0 ^ 2 + ε₁) -
        4 * ε₂ * c₀ * q.2.2 0 * q.2.2 k * (ε₂ * q.1 0 + ε₁ * q.2.1 * q.2.2 0) := by
    dsimp [D]; ring
  rw [hid]; exact h0 q hH

/-- Case 8 conformal symmetry `K_a = 2 x_a D - s^2 ∂_{x_a}` for `u_a u_a = ε_2 u_t^2 + ε_1`. -/
theorem isFirstOrderPdeSymmetryOn_case8_Ka {n : ℕ} {ε₁ ε₂ : ℝ} (hε₁ : ε₁ ^ 2 = 1)
    (hε₂ : ε₂ ^ 2 = 1) (a : Fin n) :
    IsFirstOrderPdeSymmetryOn Set.univ (case8KaSymm ε₁ ε₂ a)
      (generalizedEikonalJet1 (fun _ _ w ↦ ε₂ * w ^ 2 + ε₁)) :=
  case8_Kcoord_symm (-1) a.succ (fun z u ↦ by simp [case8KaSymm, sub_eq_add_neg, neg_smul])
    (fun _ _ ↦ rfl) fun q _ ↦ by
      rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]
      simp only [Pi.single_eq_same, mul_one, Pi.single_eq_of_ne (Fin.succ_ne_zero a)]
      linear_combination -4 * q.2.2 a.succ * q.2.1 * hε₁ +
        4 * q.2.2 a.succ * q.2.2 0 * q.1 0 * hε₂

/-- Case 8 conformal symmetry `K_u = 2 u D + ε_1 s^2 ∂_u` for `u_a u_a = ε_2 u_t^2 + ε_1`. -/
theorem isFirstOrderPdeSymmetryOn_case8_Ku {n : ℕ} {ε₁ ε₂ : ℝ} (hε₁ : ε₁ ^ 2 = 1)
    (hε₂ : ε₂ ^ 2 = 1) :
    IsFirstOrderPdeSymmetryOn Set.univ (case8KuSymm n ε₁ ε₂)
      (generalizedEikonalJet1 (fun _ _ w ↦ ε₂ * w ^ 2 + ε₁)) := by
  rw [isFirstOrderPdeSymmetryOn_iff_jet1]; intro q _ hH
  rw [generalizedEikonalJet1_apply, sub_eq_zero] at hH; rw [prolong1Action_case8]
  let X := case8KuSymm n ε₁ ε₂
  have hη : HasFDerivAt (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ X.eta p.1 p.2)
      ((4 * q.2.1) • πu (n + 1) + ε₁ • case8SqFDeriv ε₁ ε₂ q.1 q.2.1) (q.1, q.2.1) :=
    (((hasFDerivAt_sq (πu (n + 1)) (q.1, q.2.1)).const_mul 2).fun_add
      ((hasFDerivAt_case8MinkowskiSq ε₁ ε₂ q.1 q.2.1).const_mul ε₁)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by
        simp only [add_apply, smul_apply, smul_eq_mul, πu, coe_snd']; ring)
  have hξ : ∀ m, HasFDerivAt (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ X.xi p.1 p.2 m)
      ((2 * q.2.1) • πz m + (2 * q.1 m) • πu (n + 1)) (q.1, q.2.1) := fun m ↦
    (((πu (n + 1)).hasFDerivAt (x := (q.1, q.2.1)).const_mul 2).fun_mul
      ((πz m).hasFDerivAt (x := (q.1, q.2.1)))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        simp only [add_apply, smul_apply, smul_eq_mul, πz, πu, ContinuousLinearMap.comp_apply,
          coe_fst', coe_snd', proj_apply]; ring)
  obtain ⟨evU, ev0, evS⟩ := case8SqFDeriv_eval ε₁ ε₂ q.1 q.2.1
  have hp : ∀ i : Fin (n + 1), X.prolong1 q.1 q.2.1 q.2.2 i =
      ε₁ * case8SqFDeriv ε₁ ε₂ q.1 q.2.1 (Pi.single i 1, 0) +
        2 * q.2.2 i * (q.2.1 * (1 - ε₁ ^ 2) - ∑ m : Fin (n + 1), q.2.2 m * q.1 m) := fun i ↦ by
    rw [prolong1_of_hasFDerivAt X q.2.2 i hη hξ]
    simp only [add_apply, smul_apply, smul_eq_mul, πz_single, πz_unit, πu_single, πu_unit,
      mul_zero, mul_one, zero_add, add_zero, evU]
    have hm : ∀ m, q.2.2 m * (2 * q.2.1 * (Pi.single i 1 : Fin (n + 1) → ℝ) m +
        q.2.2 i * (2 * q.1 m)) =
        q.2.2 m * ((Pi.single i 1 : Fin (n + 1) → ℝ) m * (2 * q.2.1)) +
          2 * q.2.2 i * (q.2.2 m * q.1 m) := fun _ ↦ by ring
    rw [Finset.sum_congr rfl fun m _ ↦ hm m, Finset.sum_add_distrib, sum_mul_single_mul,
      ← Finset.mul_sum]; ring
  have hsum : (∑ c : Fin n, 2 * q.2.2 c.succ * X.prolong1 q.1 q.2.1 q.2.2 c.succ) =
      4 * ε₁ * ∑ c : Fin n, q.2.2 c.succ * q.1 c.succ +
        4 * (q.2.1 * (1 - ε₁ ^ 2) - ∑ m : Fin (n + 1), q.2.2 m * q.1 m) *
          ∑ c : Fin n, q.2.2 c.succ ^ 2 := by
    simp_rw [hp, evS, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, hp 0, ev0, hH, Fin.sum_univ_succ (f := fun m ↦ q.2.2 m * q.1 m)]
  linear_combination -4 * ε₁ * q.2.1 * hε₁ + 4 * ε₁ * q.2.2 0 * q.1 0 * hε₂

/-- Case 8 conformal symmetry `K_t = 2 t D + ε_2 s^2 ∂_t` for `u_a u_a = ε_2 u_t^2 + ε_1`. -/
theorem isFirstOrderPdeSymmetryOn_case8_Kt {n : ℕ} {ε₁ ε₂ : ℝ} (hε₁ : ε₁ ^ 2 = 1)
    (hε₂ : ε₂ ^ 2 = 1) :
    IsFirstOrderPdeSymmetryOn Set.univ (case8KtSymm n ε₁ ε₂)
      (generalizedEikonalJet1 (fun _ _ w ↦ ε₂ * w ^ 2 + ε₁)) :=
  case8_Kcoord_symm ε₂ 0 (fun z u ↦ by simp [case8KtSymm]) (fun _ _ ↦ rfl) fun q _ ↦ by
    simp only [Pi.single_apply, (Fin.succ_ne_zero _).symm, ↓reduceIte, mul_zero,
      Finset.sum_const_zero, mul_one]
    linear_combination 4 * ε₂ * q.2.1 * q.2.2 0 * hε₁ - 4 * ε₂ * q.1 0 * q.2.2 0 ^ 2 * hε₂

/-- In Case 8, `(ε₁, ε₂) = (-1, -1)` (`u_a u_a = -u_t^2 - 1`) admits no real-valued `C^1` solution
on any nonempty domain, justifying the exclusion `(ε₁, ε₂) ≠ (-1, -1)` (`main.tex` line 96). -/
theorem not_isGeneralizedEikonalSolOn_case8_neg_neg {n : ℕ} {Ω : Set (Spacetime n)}
    (hne : Ω.Nonempty) (u : Spacetime n → ℝ) :
    ¬ IsGeneralizedEikonalSolOn (fun _ _ w ↦ -w ^ 2 - 1) Ω u := by
  intro h; rw [isGeneralizedEikonalSolOn_iff] at h
  obtain ⟨p, hp⟩ := hne
  have heq := h.2 p hp
  have hnn : 0 ≤ spaceGradNormSq u p := spaceGradNormSq_nonneg u p
  nlinarith [sq_nonneg (timeDeriv u p)]

private lemma isFirstOrderPdeSymmetryOn_t_u_quad {n : ℕ}
    (S : Set (ScalarJet1 (n + 1))) (X : ScalarPdeVectorField (n + 1))
    (A : ℝ → ℝ) (B : ℝ) (ξ₀ : ℝ → ℝ → ℝ) (η₀ : ℝ → ℝ)
    (hξ : ∀ z u, X.xi z u = ξ₀ (z 0) u • Pi.single 0 1) (hη : ∀ z u, X.eta z u = η₀ (z 0))
    (hspec : ∀ q ∈ S, ∃ dA dηt dξt dξu : ℝ,
      HasDerivAt A dA q.2.1 ∧ HasDerivAt η₀ dηt (q.1 0) ∧
      HasFDerivAt (fun p : ℝ × ℝ ↦ ξ₀ p.1 p.2)
        (dξt • ContinuousLinearMap.fst ℝ ℝ ℝ + dξu • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (q.1 0, q.2.1) ∧
      2 * A q.2.1 * dξt - η₀ (q.1 0) * dA = 0 ∧ B * dξu + A q.2.1 * dηt = 0) :
    IsFirstOrderPdeSymmetryOn S X (generalizedEikonalJet1 (fun _ u w ↦ A u * w ^ 2 + B)) := by
  rw [isFirstOrderPdeSymmetryOn_iff_jet1]; intro q hq hH
  rw [generalizedEikonalJet1_apply, sub_eq_zero] at hH
  obtain ⟨dA, dηt, dξt, dξu, hAd, hηd, hξd, halg1, halg2⟩ := hspec q hq
  have hF : HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ A r.2.1 * r.2.2 ^ 2 + B)
      ((dA * q.2.2 0 ^ 2) • prodU + (A q.2.1 * (2 * q.2.2 0)) • prodW)
      (q.1 0, q.2.1, q.2.2 0) :=
    (hasFDerivAt_mul_uw (q.1 0) q.2.1 (q.2.2 0) hAd
      (by simpa using hasDerivAt_pow 2 (q.2.2 0))).add_const B
  rw [prolong1Action_generalizedEikonalJet1_of_hasFDerivAt X hF]
  have hηf : HasFDerivAt (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ X.eta p.1 p.2) (dηt • πz 0)
      (q.1, q.2.1) := by simp_rw [hη]; exact hηd.comp_hasFDerivAt (q.1, q.2.1) (πz 0).hasFDerivAt
  have hξf : ∀ m, HasFDerivAt (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ X.xi p.1 p.2 m)
      ((Pi.single 0 (1 : ℝ) : Fin (n + 1) → ℝ) m •
        (dξt • πz 0 + dξu • πu (n + 1))) (q.1, q.2.1) := fun m ↦ by
    simp_rw [hξ, Pi.smul_apply, smul_eq_mul,
      mul_comm _ ((Pi.single 0 (1 : ℝ) : Fin (n + 1) → ℝ) m)]
    simpa [Function.comp_def, smul_add, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.add_comp] using
      (hξd.comp (q.1, q.2.1) ((πz 0).prod (πu (n + 1))).hasFDerivAt).const_mul _
  have hp : ∀ i : Fin (n + 1), X.prolong1 q.1 q.2.1 q.2.2 i =
      dηt * (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) 0 -
        q.2.2 0 * (dξt * (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) 0 + q.2.2 i * dξu) := fun i ↦ by
    rw [prolong1_of_hasFDerivAt X q.2.2 i hηf hξf]
    simp only [add_apply, smul_apply, smul_eq_mul, πz_single, πz_unit, πu_single, πu_unit,
      mul_zero, mul_one, zero_add, add_zero]
    have hm : ∀ m, q.2.2 m * ((Pi.single 0 1 : Fin (n + 1) → ℝ) m *
        (dξt * (Pi.single i 1 : Fin (n + 1) → ℝ) 0) + q.2.2 i *
        ((Pi.single 0 1 : Fin (n + 1) → ℝ) m * dξu)) =
        q.2.2 m * ((Pi.single 0 1 : Fin (n + 1) → ℝ) m *
          (dξt * (Pi.single i 1 : Fin (n + 1) → ℝ) 0 + q.2.2 i * dξu)) := fun _ ↦ by ring
    rw [Finset.sum_congr rfl fun m _ ↦ hm m, sum_mul_single_mul]
  have hp0 : X.prolong1 q.1 q.2.1 q.2.2 0 = dηt - q.2.2 0 * (dξt + q.2.2 0 * dξu) := by
    rw [hp 0]; simp
  have hpa : ∀ a : Fin n, X.prolong1 q.1 q.2.1 q.2.2 a.succ = -q.2.2 0 * q.2.2 a.succ * dξu :=
    fun a ↦ by rw [hp a.succ]; simp only [Pi.single_eq_of_ne (Fin.succ_ne_zero a).symm, mul_zero,
      zero_sub, zero_add]; ring
  rw [hp0, hη q.1 q.2.1]; simp_rw [hpa]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, coe_fst', coe_snd',
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  have hsum : (∑ a : Fin n, 2 * q.2.2 a.succ * (-q.2.2 0 * q.2.2 a.succ * dξu)) =
      -2 * q.2.2 0 * dξu * ∑ a : Fin n, q.2.2 a.succ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, hH]; linear_combination q.2.2 0 ^ 2 * halg1 - 2 * q.2.2 0 * halg2

/-- Case 9 first extra symmetry `t ∂_t + 2 ∂_u` for `u_a u_a = ε_2 exp(u) u_t^2 + ε_1`. -/
theorem isFirstOrderPdeSymmetryOn_case9_1 (n : ℕ) (ε₁ ε₂ : ℝ) :
    IsFirstOrderPdeSymmetryOn Set.univ (case9Symm1 n)
      (generalizedEikonalJet1 (fun _ u w ↦ ε₂ * Real.exp u * w ^ 2 + ε₁)) :=
  isFirstOrderPdeSymmetryOn_t_u_quad Set.univ (case9Symm1 n) (fun u ↦ ε₂ * Real.exp u) ε₁
    (fun t _ ↦ t) (fun _ ↦ 2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun q _ ↦
      ⟨ε₂ * Real.exp q.2.1, 0, 1, 0, by simpa using (Real.hasDerivAt_exp q.2.1).const_mul ε₂,
        hasDerivAt_const (q.1 0) 2, by simpa using (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt,
        by ring, by ring⟩

/-- Case 9 second extra symmetry `(t^2 - 4 ε_1 ε_2 exp(u)) ∂_t + 4 t ∂_u`. -/
theorem isFirstOrderPdeSymmetryOn_case9_2 (n : ℕ) {ε₁ : ℝ} (ε₂ : ℝ) (hε₁ : ε₁ ^ 2 = 1) :
    IsFirstOrderPdeSymmetryOn Set.univ (case9Symm2 n ε₁ ε₂)
      (generalizedEikonalJet1 (fun _ u w ↦ ε₂ * Real.exp u * w ^ 2 + ε₁)) := by
  refine isFirstOrderPdeSymmetryOn_t_u_quad Set.univ (case9Symm2 n ε₁ ε₂)
    (fun u ↦ ε₂ * Real.exp u) ε₁ (fun t u ↦ t ^ 2 - 4 * ε₁ * ε₂ * Real.exp u) (fun t ↦ 4 * t)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun q _ ↦ ?_
  have h1 := (hasDerivAt_pow 2 (q.1 0)).comp_hasFDerivAt (q.1 0, q.2.1)
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h2 := ((Real.hasDerivAt_exp q.2.1).const_mul (4 * ε₁ * ε₂)).comp_hasFDerivAt
    (q.1 0, q.2.1) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  refine ⟨ε₂ * Real.exp q.2.1, 4, 2 * q.1 0, -4 * ε₁ * ε₂ * Real.exp q.2.1,
    by simpa using (Real.hasDerivAt_exp q.2.1).const_mul ε₂,
    by simpa using (hasDerivAt_id (q.1 0)).const_mul 4,
    (h1.fun_sub h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp only [sub_apply, smul_apply, smul_eq_mul, coe_fst', coe_snd']
      norm_num; ring),
    by ring, by linear_combination -4 * ε₂ * Real.exp q.2.1 * hε₁⟩

private lemma isFirstOrderPdeSymmetryOn_ratio_quad {n : ℕ} (X : ScalarPdeVectorField (n + 1))
    (A₀ B₀ σ₁ σ₂ : ℝ) (sc c dc f g : ℝ → ℝ)
    (hξ : ∀ z u, X.xi z u = (f (z 0) * sc u) • Pi.single 0 1) (hη : ∀ z u, X.eta z u = g (z 0))
    (hsc : ∀ u, c u ≠ 0 → HasDerivAt sc (1 / c u ^ 2) u) (hc : ∀ u, HasDerivAt c (dc u) u)
    (hf : ∀ t, HasDerivAt f (σ₁ * g t) t) (hg : ∀ t, HasDerivAt g (σ₂ * f t) t)
    (h1 : ∀ u, c u ≠ 0 → σ₁ * sc u * c u + dc u = 0) (h2 : B₀ + A₀ * σ₂ = 0) :
    IsFirstOrderPdeSymmetryOn {q : ScalarJet1 (n + 1) | c q.2.1 ≠ 0} X
      (generalizedEikonalJet1 (fun _ u w ↦ (A₀ * (c u)⁻¹ ^ 2) * w ^ 2 + B₀)) := by
  refine isFirstOrderPdeSymmetryOn_t_u_quad _ X _ B₀ (fun t u ↦ f t * sc u) g hξ hη
    fun q hq ↦ ?_
  rw [Set.mem_ofPred_eq] at hq
  have hξq : HasFDerivAt (fun p : ℝ × ℝ ↦ f p.1 * sc p.2)
      ((σ₁ * g (q.1 0) * sc q.2.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (f (q.1 0) / c q.2.1 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (q.1 0, q.2.1) := by
    simpa [div_eq_mul_inv] using hasFDerivAt_mul_tu (hf (q.1 0)) (hsc q.2.1 hq)
  refine ⟨A₀ * (-2 * dc q.2.1 / c q.2.1 ^ 3), σ₂ * f (q.1 0), σ₁ * g (q.1 0) * sc q.2.1,
    f (q.1 0) / c q.2.1 ^ 2, by simpa using (hasDerivAt_inv_sq (hc q.2.1) hq).const_mul A₀,
    hg (q.1 0), hξq, ?_, ?_⟩
  · field_simp [hq]; linear_combination 2 * A₀ * g (q.1 0) * h1 q.2.1 hq
  · field_simp [hq]; linear_combination f (q.1 0) * h2

/-- Case 10 first extra symmetry `cos t tan u ∂_t - sin t ∂_u` on `{q | cos u ≠ 0}`. -/
theorem isFirstOrderPdeSymmetryOn_case10_1 (n : ℕ) :
    IsFirstOrderPdeSymmetryOn {q : ScalarJet1 (n + 1) | Real.cos q.2.1 ≠ 0} (case10Symm1 n)
      (generalizedEikonalJet1 (fun _ u w ↦ (Real.cos u)⁻¹ ^ 2 * w ^ 2 + 1)) := by
  simpa using isFirstOrderPdeSymmetryOn_ratio_quad (case10Symm1 n) 1 1 1 (-1) Real.tan Real.cos
    (fun u ↦ -Real.sin u) Real.cos (fun t ↦ -Real.sin t) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u hu ↦ by simpa [one_div] using Real.hasDerivAt_tan hu) Real.hasDerivAt_cos
    (fun t ↦ by simpa using Real.hasDerivAt_cos t)
    (fun t ↦ by simpa using (Real.hasDerivAt_sin t).fun_neg)
    (fun u hu ↦ by rw [Real.tan_eq_sin_div_cos]; field_simp [hu]; ring) (by ring)

/-- Case 10 second extra symmetry `sin t tan u ∂_t + cos t ∂_u` on `{q | cos u ≠ 0}`. -/
theorem isFirstOrderPdeSymmetryOn_case10_2 (n : ℕ) :
    IsFirstOrderPdeSymmetryOn {q : ScalarJet1 (n + 1) | Real.cos q.2.1 ≠ 0} (case10Symm2 n)
      (generalizedEikonalJet1 (fun _ u w ↦ (Real.cos u)⁻¹ ^ 2 * w ^ 2 + 1)) := by
  simpa using isFirstOrderPdeSymmetryOn_ratio_quad (case10Symm2 n) 1 1 1 (-1) Real.tan Real.cos
    (fun u ↦ -Real.sin u) Real.sin Real.cos (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u hu ↦ by simpa [one_div] using Real.hasDerivAt_tan hu) Real.hasDerivAt_cos
    (fun t ↦ by simpa using Real.hasDerivAt_sin t) (fun t ↦ by simpa using Real.hasDerivAt_cos t)
    (fun u hu ↦ by rw [Real.tan_eq_sin_div_cos]; field_simp [hu]; ring) (by ring)

/-- Case 11 first extra symmetry `cosh t tan u ∂_t + sinh t ∂_u` for
`u_a u_a = s (cos^{-2} u · u_t^2 - 1)` (covering both `s = ±1`) on `{q | cos u ≠ 0}`. -/
theorem isFirstOrderPdeSymmetryOn_case11_1 (n : ℕ) (s : ℝ) :
    IsFirstOrderPdeSymmetryOn {q : ScalarJet1 (n + 1) | Real.cos q.2.1 ≠ 0} (case11Symm1 n)
      (generalizedEikonalJet1 (fun _ u w ↦ (s * (Real.cos u)⁻¹ ^ 2) * w ^ 2 + (-s))) :=
  isFirstOrderPdeSymmetryOn_ratio_quad (case11Symm1 n) s (-s) 1 1 Real.tan Real.cos
    (fun u ↦ -Real.sin u) Real.cosh Real.sinh (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u hu ↦ by simpa [one_div] using Real.hasDerivAt_tan hu) Real.hasDerivAt_cos
    (fun t ↦ by simpa using Real.hasDerivAt_cosh t) (fun t ↦ by simpa using Real.hasDerivAt_sinh t)
    (fun u hu ↦ by rw [Real.tan_eq_sin_div_cos]; field_simp [hu]; ring) (by ring)

/-- Case 11 second extra symmetry `sinh t tan u ∂_t + cosh t ∂_u` for
`u_a u_a = s (cos^{-2} u · u_t^2 - 1)` (covering both `s = ±1`) on `{q | cos u ≠ 0}`. -/
theorem isFirstOrderPdeSymmetryOn_case11_2 (n : ℕ) (s : ℝ) :
    IsFirstOrderPdeSymmetryOn {q : ScalarJet1 (n + 1) | Real.cos q.2.1 ≠ 0} (case11Symm2 n)
      (generalizedEikonalJet1 (fun _ u w ↦ (s * (Real.cos u)⁻¹ ^ 2) * w ^ 2 + (-s))) :=
  isFirstOrderPdeSymmetryOn_ratio_quad (case11Symm2 n) s (-s) 1 1 Real.tan Real.cos
    (fun u ↦ -Real.sin u) Real.sinh Real.cosh (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u hu ↦ by simpa [one_div] using Real.hasDerivAt_tan hu) Real.hasDerivAt_cos
    (fun t ↦ by simpa using Real.hasDerivAt_sinh t) (fun t ↦ by simpa using Real.hasDerivAt_cosh t)
    (fun u hu ↦ by rw [Real.tan_eq_sin_div_cos]; field_simp [hu]; ring) (by ring)

/-- Case 12 first extra symmetry `cosh t tanh u ∂_t - sinh t ∂_u`. -/
theorem isFirstOrderPdeSymmetryOn_case12_1 (n : ℕ) :
    IsFirstOrderPdeSymmetryOn Set.univ (case12Symm1 n)
      (generalizedEikonalJet1 (fun _ u w ↦ (Real.cosh u)⁻¹ ^ 2 * w ^ 2 + 1)) := by
  have hU : {q : ScalarJet1 (n + 1) | Real.cosh q.2.1 ≠ 0} = Set.univ :=
    Set.eq_univ_of_forall fun q ↦ (Real.cosh_pos q.2.1).ne'
  simpa [hU] using isFirstOrderPdeSymmetryOn_ratio_quad (case12Symm1 n) 1 1 (-1) (-1) Real.tanh
    Real.cosh Real.sinh Real.cosh (fun t ↦ -Real.sinh t) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u _ ↦ hasDerivAt_tanh_self u) Real.hasDerivAt_cosh
    (fun t ↦ by simpa using Real.hasDerivAt_cosh t)
    (fun t ↦ by simpa using (Real.hasDerivAt_sinh t).fun_neg)
    (fun u hu ↦ by rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hu]; ring) (by ring)

/-- Case 12 second extra symmetry `sinh t tanh u ∂_t - cosh t ∂_u`. -/
theorem isFirstOrderPdeSymmetryOn_case12_2 (n : ℕ) :
    IsFirstOrderPdeSymmetryOn Set.univ (case12Symm2 n)
      (generalizedEikonalJet1 (fun _ u w ↦ (Real.cosh u)⁻¹ ^ 2 * w ^ 2 + 1)) := by
  have hU : {q : ScalarJet1 (n + 1) | Real.cosh q.2.1 ≠ 0} = Set.univ :=
    Set.eq_univ_of_forall fun q ↦ (Real.cosh_pos q.2.1).ne'
  simpa [hU] using isFirstOrderPdeSymmetryOn_ratio_quad (case12Symm2 n) 1 1 (-1) (-1) Real.tanh
    Real.cosh Real.sinh Real.sinh (fun t ↦ -Real.cosh t) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u _ ↦ hasDerivAt_tanh_self u) Real.hasDerivAt_cosh
    (fun t ↦ by simpa using Real.hasDerivAt_sinh t)
    (fun t ↦ by simpa using (Real.hasDerivAt_cosh t).fun_neg)
    (fun u hu ↦ by rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hu]; ring) (by ring)

/-- Complete Case 3 basis symmetries on `{q | q.2.1 ≠ 0}` for any `δ : ℝ` and locally
differentiable `h`. -/
theorem isFirstOrderPdeSymmetryOn_case3_basis (n : ℕ) (δ : ℝ) {h : ℝ → ℝ}
    (hh : ∀ w : ℝ, DifferentiableAt ℝ h w) :
    let S : Set (ScalarJet1 (n + 1)) := {q | q.2.1 ≠ 0}
    let H := generalizedEikonalJet1 (fun _ u w ↦ |u| ^ (2 - δ) * h w)
    (∀ a : Fin n, IsFirstOrderPdeSymmetryOn S (spaceTransSymm a) H) ∧
      (∀ a b : Fin n, IsFirstOrderPdeSymmetryOn S (spaceRotSymm a b) H) ∧
      IsFirstOrderPdeSymmetryOn S (timeTransSymm n) H ∧
      IsFirstOrderPdeSymmetryOn S (case3Symm n δ) H := by
  intro S H
  have hdiff3 : ∀ q ∈ S, DifferentiableAt ℝ
      (fun r : ℝ × ℝ × ℝ ↦ |r.2.1| ^ (2 - δ) * h r.2.2) (q.1 0, q.2.1, q.2.2 0) :=
    fun q hq ↦
      (DifferentiableAt.comp (q.1 0, q.2.1, q.2.2 0)
        (hasDerivAt_abs_rpow (2 - δ) hq).differentiableAt prodU.differentiableAt).mul
        (DifferentiableAt.comp (q.1 0, q.2.1, q.2.2 0) (hh (q.2.2 0)) prodW.differentiableAt)
  have hdiff2 : ∀ q ∈ S, DifferentiableAt ℝ
      (fun r : ℝ × ℝ ↦ |r.1| ^ (2 - δ) * h r.2) (q.2.1, q.2.2 0) := fun q hq ↦
    (DifferentiableAt.comp (q.2.1, q.2.2 0) (hasDerivAt_abs_rpow (2 - δ) hq).differentiableAt
      (ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt).mul
      (DifferentiableAt.comp (q.2.1, q.2.2 0) (hh (q.2.2 0))
        (ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt)
  exact ⟨fun a ↦ isFirstOrderPdeSymmetryOn_spaceTrans S a hdiff3,
    fun a b ↦ isFirstOrderPdeSymmetryOn_spaceRot S a b hdiff3,
    isFirstOrderPdeSymmetryOn_timeTrans_of_timeIndep S hdiff2,
    isFirstOrderPdeSymmetryOn_case3 S (fun _ hq ↦ hq) δ fun q _ ↦ hh (q.2.2 0)⟩

/-- Complete Case 6 basis symmetries on `{q | q.2.2 0 ≠ 0}` for any `β : ℝ`. -/
theorem isFirstOrderPdeSymmetryOn_case6_basis (n : ℕ) (β : ℝ) :
    let S : Set (ScalarJet1 (n + 1)) := {q | q.2.2 0 ≠ 0}
    let F : ℝ → ℝ := fun w ↦ |w| ^ β
    let H := modifiedEikonalJet1 F
    (∀ a : Fin n, IsFirstOrderPdeSymmetryOn S (spaceTransSymm a) H) ∧
      (∀ a b : Fin n, IsFirstOrderPdeSymmetryOn S (spaceRotSymm a b) H) ∧
      IsFirstOrderPdeSymmetryOn S (timeTransSymm n)
        (generalizedEikonalJet1 (fun _ _ w ↦ F w)) ∧
      IsFirstOrderPdeSymmetryOn S (fieldTransSymm n) H ∧
      IsFirstOrderPdeSymmetryOn S (scalingSymm n) H ∧
      IsFirstOrderPdeSymmetryOn S (case6Symm n β) H := by
  intro S F H
  have hF : ∀ q ∈ S, DifferentiableAt ℝ F (q.2.2 0) :=
    fun q hq ↦ (hasDerivAt_abs_rpow β hq).differentiableAt
  have hF3 : ∀ q ∈ S, DifferentiableAt ℝ (fun r : ℝ × ℝ × ℝ ↦ F r.2.2) (q.1 0, q.2.1, q.2.2 0) :=
    fun q hq ↦ by simpa [Function.comp_def] using ((hF q hq).hasDerivAt.comp_hasFDerivAt
      (q.1 0, q.2.1, q.2.2 0) prodW.hasFDerivAt).differentiableAt
  have hF2 : ∀ q ∈ S, DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ F r.2) (q.2.1, q.2.2 0) :=
    fun q hq ↦ by simpa [Function.comp_def] using ((hF q hq).hasDerivAt.comp_hasFDerivAt
      (q.2.1, q.2.2 0) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).differentiableAt
  have hH : H = generalizedEikonalJet1 (fun _ _ w ↦ F w) :=
    funext fun r ↦ by simp only [H, modifiedEikonalJet1_apply, generalizedEikonalJet1_apply]
  exact ⟨fun a ↦ hH ▸ isFirstOrderPdeSymmetryOn_spaceTrans S a hF3,
    fun a b ↦ hH ▸ isFirstOrderPdeSymmetryOn_spaceRot S a b hF3,
    isFirstOrderPdeSymmetryOn_timeTrans_of_timeIndep S hF2,
    isFirstOrderPdeSymmetryOn_fieldTrans_modifiedEikonalJet1 S hF,
    isFirstOrderPdeSymmetryOn_scaling_modifiedEikonalJet1 S hF,
    isFirstOrderPdeSymmetryOn_case6 β⟩

private lemma hasFDerivAt_inv_cos_sq_mul_sq (A₀ B₀ t u w : ℝ) (hu : Real.cos u ≠ 0) :
    DifferentiableAt ℝ (fun r : ℝ × ℝ × ℝ ↦ A₀ * (Real.cos r.2.1)⁻¹ ^ 2 * r.2.2 ^ 2 + B₀)
      (t, u, w) := by
  have h1 : DifferentiableAt ℝ (fun r : ℝ × ℝ × ℝ ↦ A₀ * (Real.cos r.2.1)⁻¹ ^ 2) (t, u, w) := by
    simpa [Function.comp_def] using (((hasDerivAt_inv_sq (Real.hasDerivAt_cos u) hu).const_mul A₀
      ).comp_hasFDerivAt (t, u, w) prodU.hasFDerivAt).differentiableAt
  have h2 : DifferentiableAt ℝ (fun r : ℝ × ℝ × ℝ ↦ r.2.2 ^ 2) (t, u, w) := by
    simpa [Function.comp_def] using ((hasDerivAt_pow 2 w).comp_hasFDerivAt
      (t, u, w) prodW.hasFDerivAt).differentiableAt
  exact (h1.mul h2).add_const B₀

private lemma hasFDerivAt_inv_cos_sq_mul_sq_tu (A₀ B₀ u w : ℝ) (hu : Real.cos u ≠ 0) :
    DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ A₀ * (Real.cos r.1)⁻¹ ^ 2 * r.2 ^ 2 + B₀) (u, w) := by
  have h1 : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ A₀ * (Real.cos r.1)⁻¹ ^ 2) (u, w) := by
    simpa [Function.comp_def] using (((hasDerivAt_inv_sq (Real.hasDerivAt_cos u) hu).const_mul A₀
      ).comp_hasFDerivAt (u, w) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).differentiableAt
  have h2 : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ r.2 ^ 2) (u, w) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt (x := (u, w))).pow 2
  exact (h1.mul h2).add_const B₀

/-- Complete Case 10 basis symmetries on `{q | Real.cos q.2.1 ≠ 0}`. -/
theorem isFirstOrderPdeSymmetryOn_case10_basis (n : ℕ) :
    let S : Set (ScalarJet1 (n + 1)) := {q | Real.cos q.2.1 ≠ 0}
    let H := generalizedEikonalJet1 (fun _ u w ↦ (Real.cos u)⁻¹ ^ 2 * w ^ 2 + 1)
    (∀ a : Fin n, IsFirstOrderPdeSymmetryOn S (spaceTransSymm a) H) ∧
      (∀ a b : Fin n, IsFirstOrderPdeSymmetryOn S (spaceRotSymm a b) H) ∧
      IsFirstOrderPdeSymmetryOn S (timeTransSymm n) H ∧
      IsFirstOrderPdeSymmetryOn S (case10Symm1 n) H ∧
      IsFirstOrderPdeSymmetryOn S (case10Symm2 n) H := by
  intro S H
  refine ⟨fun a ↦ isFirstOrderPdeSymmetryOn_spaceTrans S a fun q hq ↦ ?_,
    fun a b ↦ isFirstOrderPdeSymmetryOn_spaceRot S a b fun q hq ↦ ?_,
    isFirstOrderPdeSymmetryOn_timeTrans_of_timeIndep S fun q hq ↦ ?_,
    isFirstOrderPdeSymmetryOn_case10_1 n, isFirstOrderPdeSymmetryOn_case10_2 n⟩
  · simpa using hasFDerivAt_inv_cos_sq_mul_sq 1 1 (q.1 0) q.2.1 (q.2.2 0) hq
  · simpa using hasFDerivAt_inv_cos_sq_mul_sq 1 1 (q.1 0) q.2.1 (q.2.2 0) hq
  · simpa using hasFDerivAt_inv_cos_sq_mul_sq_tu 1 1 q.2.1 (q.2.2 0) hq

/-- Complete Case 11 basis symmetries on `{q | Real.cos q.2.1 ≠ 0}` for any `s : ℝ` (`s = ±1`). -/
theorem isFirstOrderPdeSymmetryOn_case11_basis (n : ℕ) (s : ℝ) :
    let S : Set (ScalarJet1 (n + 1)) := {q | Real.cos q.2.1 ≠ 0}
    let H := generalizedEikonalJet1 (fun _ u w ↦ (s * (Real.cos u)⁻¹ ^ 2) * w ^ 2 + (-s))
    (∀ a : Fin n, IsFirstOrderPdeSymmetryOn S (spaceTransSymm a) H) ∧
      (∀ a b : Fin n, IsFirstOrderPdeSymmetryOn S (spaceRotSymm a b) H) ∧
      IsFirstOrderPdeSymmetryOn S (timeTransSymm n) H ∧
      IsFirstOrderPdeSymmetryOn S (case11Symm1 n) H ∧
      IsFirstOrderPdeSymmetryOn S (case11Symm2 n) H := by
  intro S H
  exact ⟨fun a ↦ isFirstOrderPdeSymmetryOn_spaceTrans S a fun q hq ↦
      hasFDerivAt_inv_cos_sq_mul_sq s (-s) (q.1 0) q.2.1 (q.2.2 0) hq,
    fun a b ↦ isFirstOrderPdeSymmetryOn_spaceRot S a b fun q hq ↦
      hasFDerivAt_inv_cos_sq_mul_sq s (-s) (q.1 0) q.2.1 (q.2.2 0) hq,
    isFirstOrderPdeSymmetryOn_timeTrans_of_timeIndep S fun q hq ↦
      hasFDerivAt_inv_cos_sq_mul_sq_tu s (-s) q.2.1 (q.2.2 0) hq,
    isFirstOrderPdeSymmetryOn_case11_1 n s, isFirstOrderPdeSymmetryOn_case11_2 n s⟩

end SymmetryProofs

end Papers.arxiv_2412_09636
