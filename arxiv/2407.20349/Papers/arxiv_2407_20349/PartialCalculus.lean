module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Leo Kaminski, Ian A. B.
   Strachan, "Legendre transforms for type $A_{n}$ and $B_{n}$ $\vee$-systems",
   arXiv:2407.20349v1, https://arxiv.org/abs/2407.20349, DOI:
   https://doi.org/10.1088/1751-8121/ad8cb3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.Complex.PartialDeriv

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Complex Partial Calculus on `Fin n → ℂ`

Complex Fréchet partial calculus infrastructure on `Fin n → ℂ` built on top of
`TauCeti.partialDeriv`, supporting higher-order partial derivatives, Schwarz symmetry,
linearity, and affine/nonlinear chain rules for Feigin--Kaminski--Strachan (`arXiv:2407.20349v1`).

## Main declarations

* `Papers.arxiv_2407_20349.secondPartial`, `Papers.arxiv_2407_20349.thirdPartial`,
  `Papers.arxiv_2407_20349.thirdDerivMatrix`
* `Papers.arxiv_2407_20349.eventuallyEq_partialDeriv`,
  `Papers.arxiv_2407_20349.eventuallyEq_secondPartial`,
  `Papers.arxiv_2407_20349.eventuallyEq_thirdPartial`,
  `Papers.arxiv_2407_20349.eventuallyEq_thirdDerivMatrix_eq`,
  `Papers.arxiv_2407_20349.hasFDerivAt_partialDeriv_eq`,
  `Papers.arxiv_2407_20349.partialDeriv_eq_deriv`,
  `Papers.arxiv_2407_20349.fderiv_apply_eq_sum_partialDeriv`,
  `Papers.arxiv_2407_20349.partialDeriv_coord`
* `Papers.arxiv_2407_20349.contDiffAt_partialDeriv`,
  `Papers.arxiv_2407_20349.contDiffAt_secondPartial`,
  `Papers.arxiv_2407_20349.contDiffOn_partialDeriv`,
  `Papers.arxiv_2407_20349.contDiffOn_secondPartial`
* `Papers.arxiv_2407_20349.secondPartial_comm`,
  `Papers.arxiv_2407_20349.thirdPartial_comm_fst_snd`,
  `Papers.arxiv_2407_20349.thirdPartial_comm_snd_thd`,
  `Papers.arxiv_2407_20349.thirdPartial_comm_fst_thd`
* `Papers.arxiv_2407_20349.secondPartial_comp_linear`,
  `Papers.arxiv_2407_20349.thirdPartial_comp_linear`,
  `Papers.arxiv_2407_20349.partialDeriv_comp_map`,
  `Papers.arxiv_2407_20349.partialDeriv_comp_affine`,
  `Papers.arxiv_2407_20349.secondPartial_comp_affine`,
  `Papers.arxiv_2407_20349.thirdPartial_comp_affine`,
  `Papers.arxiv_2407_20349.thirdPartial_comp_linearEquiv`,
  `Papers.arxiv_2407_20349.thirdDerivMatrix_comp_affine`

## Source correspondence

Corresponds to Section 1 differential calculus notation in
`main.tex` (`arXiv:2407.20349v1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_20349

open Filter Matrix Set TauCeti
open scoped ContDiff Topology

section ComplexPartialCalculus

variable {n : ℕ}

/-- Second complex Fréchet partial derivative $\partial_i \partial_j F(x)$. -/
noncomputable def secondPartial (i j : Fin n) (F : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) : ℂ :=
  partialDeriv i (partialDeriv j F) x

/-- Third complex Fréchet partial derivative $\partial_k \partial_r \partial_s F(x)$. -/
noncomputable def thirdPartial (k r s : Fin n) (F : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) : ℂ :=
  partialDeriv k (secondPartial r s F) x

/-- Third-order derivative matrix $F_k(x)$ with $(r, s)$-entry
$\partial_k \partial_r \partial_s F(x)$. -/
noncomputable def thirdDerivMatrix (F : (Fin n → ℂ) → ℂ) (k : Fin n) (x : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun r s ↦ thirdPartial k r s F x

/-- Definitional unfolding of `secondPartial`. -/
theorem secondPartial_def (i j : Fin n) (F : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    secondPartial i j F x = partialDeriv i (partialDeriv j F) x := by
  rfl

/-- Definitional unfolding of `thirdPartial`. -/
theorem thirdPartial_def (k r s : Fin n) (F : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    thirdPartial k r s F x = partialDeriv k (secondPartial r s F) x := by
  rfl

/-- Definitional unfolding of `thirdDerivMatrix`. -/
theorem thirdDerivMatrix_def (F : (Fin n → ℂ) → ℂ) (k : Fin n) (x : Fin n → ℂ) :
    thirdDerivMatrix F k x = Matrix.of fun r s ↦ thirdPartial k r s F x := by
  rfl

/-- Entry evaluation for `thirdDerivMatrix`. -/
@[simp, grind =]
theorem thirdDerivMatrix_apply (F : (Fin n → ℂ) → ℂ) (k r s : Fin n) (x : Fin n → ℂ) :
    thirdDerivMatrix F k x r s = thirdPartial k r s F x := by
  rfl

/-- First partial derivative of a constant function vanishes. -/
theorem partialDeriv_const (i : Fin n) (c : ℂ) (x : Fin n → ℂ) :
    partialDeriv i (fun _ ↦ c) x = 0 := by
  simp [TauCeti.partialDeriv_apply]

/-- Second partial derivative of a constant function vanishes. -/
theorem secondPartial_const (i j : Fin n) (c : ℂ) (x : Fin n → ℂ) :
    secondPartial i j (fun _ ↦ c) x = 0 := by
  rw [secondPartial_def, show partialDeriv j (fun _ : Fin n → ℂ ↦ c) = fun _ ↦ 0 from
    funext (partialDeriv_const j c), partialDeriv_const]

/-- Third partial derivative of a constant function vanishes. -/
theorem thirdPartial_const (k r s : Fin n) (c : ℂ) (x : Fin n → ℂ) :
    thirdPartial k r s (fun _ ↦ c) x = 0 := by
  rw [thirdPartial_def, show secondPartial r s (fun _ : Fin n → ℂ ↦ c) = fun _ ↦ 0 from
    funext (secondPartial_const r s c), partialDeriv_const]

/-- Third-derivative matrix of a constant function vanishes. -/
theorem thirdDerivMatrix_const (c : ℂ) (k : Fin n) (x : Fin n → ℂ) :
    thirdDerivMatrix (fun _ ↦ c) k x = 0 := by
  ext r s; exact thirdPartial_const k r s c x

@[simp, grind =]
theorem partialDeriv_zero (i : Fin n) (x : Fin n → ℂ) :
    partialDeriv i (0 : (Fin n → ℂ) → ℂ) x = 0 :=
  partialDeriv_const i 0 x

@[simp, grind =]
theorem secondPartial_zero (i j : Fin n) (x : Fin n → ℂ) :
    secondPartial i j (0 : (Fin n → ℂ) → ℂ) x = 0 :=
  secondPartial_const i j 0 x

@[simp, grind =]
theorem thirdPartial_zero (k r s : Fin n) (x : Fin n → ℂ) :
    thirdPartial k r s (0 : (Fin n → ℂ) → ℂ) x = 0 :=
  thirdPartial_const k r s 0 x

@[simp, grind =]
theorem thirdDerivMatrix_zero (k : Fin n) (x : Fin n → ℂ) :
    thirdDerivMatrix (0 : (Fin n → ℂ) → ℂ) k x = 0 :=
  thirdDerivMatrix_const 0 k x

/-- First partial derivatives depend only on the germ near `x`. -/
theorem eventuallyEq_partialDeriv {F G : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (h : F =ᶠ[𝓝 x] G) (i : Fin n) : partialDeriv i F =ᶠ[𝓝 x] partialDeriv i G :=
  h.eventuallyEq_nhds.mono fun _ hy ↦ by simp only [TauCeti.partialDeriv_apply, hy.fderiv_eq]

/-- Pointwise equality of first partial derivatives from a germ equality. -/
theorem eventuallyEq_partialDeriv_eq {F G : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (h : F =ᶠ[𝓝 x] G) (i : Fin n) : partialDeriv i F x = partialDeriv i G x :=
  (eventuallyEq_partialDeriv h i).eq_of_nhds

/-- Second partial derivatives depend only on the germ near `x`. -/
theorem eventuallyEq_secondPartial {F G : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (h : F =ᶠ[𝓝 x] G) (i j : Fin n) : secondPartial i j F =ᶠ[𝓝 x] secondPartial i j G := by
  have h' : partialDeriv j F =ᶠ[𝓝 x] partialDeriv j G := eventuallyEq_partialDeriv h j
  exact (eventuallyEq_partialDeriv h' i).mono fun _ hy ↦ by
    simpa only [secondPartial_def] using hy

/-- Pointwise equality of second partial derivatives from a germ equality. -/
theorem eventuallyEq_secondPartial_eq {F G : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (h : F =ᶠ[𝓝 x] G) (i j : Fin n) : secondPartial i j F x = secondPartial i j G x :=
  (eventuallyEq_secondPartial h i j).eq_of_nhds

/-- Third partial derivatives depend only on the germ near `x`. -/
theorem eventuallyEq_thirdPartial {F G : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (h : F =ᶠ[𝓝 x] G) (k r s : Fin n) : thirdPartial k r s F =ᶠ[𝓝 x] thirdPartial k r s G := by
  have h' : secondPartial r s F =ᶠ[𝓝 x] secondPartial r s G := eventuallyEq_secondPartial h r s
  exact (eventuallyEq_partialDeriv h' k).mono fun _ hy ↦ by
    simpa only [thirdPartial_def] using hy

/-- Pointwise equality of third partial derivatives from a germ equality. -/
theorem eventuallyEq_thirdPartial_eq {F G : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (h : F =ᶠ[𝓝 x] G) (k r s : Fin n) : thirdPartial k r s F x = thirdPartial k r s G x :=
  (eventuallyEq_thirdPartial h k r s).eq_of_nhds

/-- Pointwise equality of third-derivative matrices from a germ equality. -/
theorem eventuallyEq_thirdDerivMatrix_eq {F G : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (h : F =ᶠ[𝓝 x] G) (k : Fin n) : thirdDerivMatrix F k x = thirdDerivMatrix G k x := by
  ext r s; exact eventuallyEq_thirdPartial_eq h k r s

/-- Evaluating `HasFDerivAt` on the `i`-th basis vector gives `TauCeti.partialDeriv`. -/
theorem hasFDerivAt_partialDeriv_eq {F : (Fin n → ℂ) → ℂ}
    {F' : (Fin n → ℂ) →L[ℂ] ℂ} {x : Fin n → ℂ} (hF : HasFDerivAt F F' x) (i : Fin n) :
    partialDeriv i F x = F' (Pi.single i 1) := by
  rw [TauCeti.partialDeriv_apply, hF.fderiv]

/-- For `F` differentiable at `x`, `TauCeti.partialDeriv i F x` equals the `i`-th slice
derivative. -/
theorem partialDeriv_eq_deriv {F : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hF : DifferentiableAt ℂ F x) (i : Fin n) :
    partialDeriv i F x = deriv (fun t : ℂ ↦ F (Function.update x i t)) (x i) :=
  TauCeti.partialDeriv_eq_deriv_update hF i

/-- Directional Fréchet derivative expanded in partial derivatives. -/
theorem fderiv_apply_eq_sum_partialDeriv (F : (Fin n → ℂ) → ℂ) (x v : Fin n → ℂ) :
    fderiv ℂ F x v = ∑ i : Fin n, v i * partialDeriv i F x := by
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℂ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, TauCeti.partialDeriv_apply]

/-- Partial derivative of a coordinate projection. -/
theorem partialDeriv_coord (i j : Fin n) (x : Fin n → ℂ) :
    partialDeriv i (fun y : Fin n → ℂ ↦ y j) x = if j = i then 1 else 0 := by
  rw [hasFDerivAt_partialDeriv_eq (hasFDerivAt_apply j x)]; simp [Pi.single_apply]

/-- Regularity preservation for `TauCeti.partialDeriv` at a point. -/
theorem contDiffAt_partialDeriv {m N : ℕ∞ω} {F : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hF : ContDiffAt ℂ N F x) (hm : m + 1 ≤ N) (i : Fin n) :
    ContDiffAt ℂ m (partialDeriv i F) x := by
  rw [TauCeti.partialDeriv_def]; exact (hF.fderiv_right hm).clm_apply contDiffAt_const

/-- Regularity preservation for `secondPartial` at a point. -/
theorem contDiffAt_secondPartial {m N : ℕ∞ω} {F : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hF : ContDiffAt ℂ N F x) (hm : m + 2 ≤ N) (i j : Fin n) :
    ContDiffAt ℂ m (secondPartial i j F) x := by
  rw [← one_add_one_eq_two, ← add_assoc] at hm
  exact contDiffAt_partialDeriv (contDiffAt_partialDeriv hF hm j) le_rfl i

/-- Regularity preservation for `TauCeti.partialDeriv` on an open set. -/
theorem contDiffOn_partialDeriv {m N : ℕ∞ω} {F : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hF : ContDiffOn ℂ N F U) (hU : IsOpen U) (hm : m + 1 ≤ N) (i : Fin n) :
    ContDiffOn ℂ m (partialDeriv i F) U := by
  rw [TauCeti.partialDeriv_def]; exact (hF.fderiv_of_isOpen hU hm).clm_apply contDiffOn_const

/-- Regularity preservation for `secondPartial` on an open set. -/
theorem contDiffOn_secondPartial {m N : ℕ∞ω} {F : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hF : ContDiffOn ℂ N F U) (hU : IsOpen U) (hm : m + 2 ≤ N) (i j : Fin n) :
    ContDiffOn ℂ m (secondPartial i j F) U := by
  rw [← one_add_one_eq_two, ← add_assoc] at hm
  exact contDiffOn_partialDeriv (contDiffOn_partialDeriv hF hU hm j) hU le_rfl i

private lemma contDiffAt_two_ev {F : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ} (hF : ContDiffAt ℂ 2 F x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ F y :=
  ((hF.of_le (m := 1) (by norm_num)).eventually (by norm_num)).mono fun _ hy ↦
    hy.differentiableAt one_ne_zero

private lemma contDiffAt_three_ev {F : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ} (hF : ContDiffAt ℂ 3 F x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℂ 2 F y := (hF.of_le (m := 2) (by norm_num)).eventually (by norm_num)

/-- Additivity of `TauCeti.partialDeriv` at a differentiable point. -/
theorem partialDeriv_add {F G : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hF : DifferentiableAt ℂ F x) (hG : DifferentiableAt ℂ G x) (i : Fin n) :
    partialDeriv i (fun y ↦ F y + G y) x = partialDeriv i F x + partialDeriv i G x := by
  simp [TauCeti.partialDeriv_apply, fderiv_fun_add hF hG]

/-- Subtraction rule for `TauCeti.partialDeriv` at a differentiable point. -/
theorem partialDeriv_sub {F G : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hF : DifferentiableAt ℂ F x) (hG : DifferentiableAt ℂ G x) (i : Fin n) :
    partialDeriv i (fun y ↦ F y - G y) x = partialDeriv i F x - partialDeriv i G x := by
  simp [TauCeti.partialDeriv_apply, fderiv_fun_sub hF hG]

/-- Negation rule for `TauCeti.partialDeriv`. -/
theorem partialDeriv_neg (F : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) (i : Fin n) :
    partialDeriv i (fun y ↦ -F y) x = -partialDeriv i F x := by
  simp [TauCeti.partialDeriv_apply, fderiv_fun_neg]

/-- Constant scalar multiplication rule for `TauCeti.partialDeriv`. -/
theorem partialDeriv_const_mul (c : ℂ) (F : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) (i : Fin n) :
    partialDeriv i (fun y ↦ c * F y) x = c * partialDeriv i F x := by
  rw [TauCeti.partialDeriv_const_mul]

/-- Finite-sum rule for `TauCeti.partialDeriv`. -/
theorem partialDeriv_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℂ) → ℂ) {x : Fin n → ℂ}
    (hf : ∀ a ∈ s, DifferentiableAt ℂ (f a) x) (i : Fin n) :
    partialDeriv i (fun y ↦ ∑ a ∈ s, f a y) x = ∑ a ∈ s, partialDeriv i (f a) x := by
  simp [TauCeti.partialDeriv_apply, fderiv_fun_sum hf]

/-- Additivity of `secondPartial` for $C^2$ functions. -/
theorem secondPartial_add {F G : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hF : ContDiffAt ℂ 2 F x) (hG : ContDiffAt ℂ 2 G x) (i j : Fin n) :
    secondPartial i j (fun y ↦ F y + G y) x = secondPartial i j F x + secondPartial i j G x := by
  have hev : partialDeriv j (fun y ↦ F y + G y) =ᶠ[𝓝 x]
      fun y ↦ partialDeriv j F y + partialDeriv j G y :=
    (contDiffAt_two_ev hF).mp ((contDiffAt_two_ev hG).mono fun _ h2 h1 ↦ partialDeriv_add h1 h2 j)
  rw [secondPartial_def, eventuallyEq_partialDeriv_eq hev]
  exact partialDeriv_add ((contDiffAt_partialDeriv hF (m := 1) (by norm_num) j).differentiableAt
    one_ne_zero) ((contDiffAt_partialDeriv hG (m := 1) (by norm_num) j).differentiableAt
    one_ne_zero) i

/-- Subtraction rule for `secondPartial` for $C^2$ functions. -/
theorem secondPartial_sub {F G : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hF : ContDiffAt ℂ 2 F x) (hG : ContDiffAt ℂ 2 G x) (i j : Fin n) :
    secondPartial i j (fun y ↦ F y - G y) x = secondPartial i j F x - secondPartial i j G x := by
  have hev : partialDeriv j (fun y ↦ F y - G y) =ᶠ[𝓝 x]
      fun y ↦ partialDeriv j F y - partialDeriv j G y :=
    (contDiffAt_two_ev hF).mp ((contDiffAt_two_ev hG).mono fun _ h2 h1 ↦ partialDeriv_sub h1 h2 j)
  rw [secondPartial_def, eventuallyEq_partialDeriv_eq hev]
  exact partialDeriv_sub ((contDiffAt_partialDeriv hF (m := 1) (by norm_num) j).differentiableAt
    one_ne_zero) ((contDiffAt_partialDeriv hG (m := 1) (by norm_num) j).differentiableAt
    one_ne_zero) i

/-- Negation rule for `secondPartial`. -/
theorem secondPartial_neg (F : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) (i j : Fin n) :
    secondPartial i j (fun y ↦ -F y) x = -secondPartial i j F x := by
  rw [secondPartial_def, show partialDeriv j (fun y ↦ -F y) = fun y ↦ -partialDeriv j F y from
    funext fun y ↦ partialDeriv_neg F y j, partialDeriv_neg, secondPartial_def]

/-- Constant scalar multiplication rule for `secondPartial`. -/
theorem secondPartial_const_mul (c : ℂ) (F : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) (i j : Fin n) :
    secondPartial i j (fun y ↦ c * F y) x = c * secondPartial i j F x := by
  rw [secondPartial_def, TauCeti.partialDeriv_const_mul, partialDeriv_const_mul, secondPartial_def]

/-- Finite-sum rule for `secondPartial` for $C^2$ summands. -/
theorem secondPartial_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℂ) → ℂ) {x : Fin n → ℂ}
    (hf : ∀ a ∈ s, ContDiffAt ℂ 2 (f a) x) (i j : Fin n) :
    secondPartial i j (fun y ↦ ∑ a ∈ s, f a y) x = ∑ a ∈ s, secondPartial i j (f a) x := by
  have hev : partialDeriv j (fun y ↦ ∑ a ∈ s, f a y) =ᶠ[𝓝 x]
      fun y ↦ ∑ a ∈ s, partialDeriv j (f a) y :=
    (s.eventually_all.2 fun a ha ↦ contDiffAt_two_ev (hf a ha)).mono fun _ hy ↦
      partialDeriv_sum s f hy j
  rw [secondPartial_def, eventuallyEq_partialDeriv_eq hev]
  exact partialDeriv_sum s (fun a ↦ partialDeriv j (f a))
    (fun a ha ↦ (contDiffAt_partialDeriv (hf a ha) (m := 1) (by norm_num) j).differentiableAt
      one_ne_zero) i

/-- Additivity of `thirdPartial` for $C^3$ functions. -/
theorem thirdPartial_add {F G : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hF : ContDiffAt ℂ 3 F x) (hG : ContDiffAt ℂ 3 G x) (k r s : Fin n) :
    thirdPartial k r s (fun y ↦ F y + G y) x = thirdPartial k r s F x + thirdPartial k r s G x := by
  have hev : secondPartial r s (fun y ↦ F y + G y) =ᶠ[𝓝 x]
      fun y ↦ secondPartial r s F y + secondPartial r s G y :=
    (contDiffAt_three_ev hF).mp
      ((contDiffAt_three_ev hG).mono fun _ h2 h1 ↦ secondPartial_add h1 h2 r s)
  rw [thirdPartial_def, eventuallyEq_partialDeriv_eq hev]
  exact partialDeriv_add ((contDiffAt_secondPartial hF (m := 1) (by norm_num) r s).differentiableAt
    one_ne_zero) ((contDiffAt_secondPartial hG (m := 1) (by norm_num) r s).differentiableAt
    one_ne_zero) k

/-- Subtraction rule for `thirdPartial` for $C^3$ functions. -/
theorem thirdPartial_sub {F G : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hF : ContDiffAt ℂ 3 F x) (hG : ContDiffAt ℂ 3 G x) (k r s : Fin n) :
    thirdPartial k r s (fun y ↦ F y - G y) x = thirdPartial k r s F x - thirdPartial k r s G x := by
  have hev : secondPartial r s (fun y ↦ F y - G y) =ᶠ[𝓝 x]
      fun y ↦ secondPartial r s F y - secondPartial r s G y :=
    (contDiffAt_three_ev hF).mp
      ((contDiffAt_three_ev hG).mono fun _ h2 h1 ↦ secondPartial_sub h1 h2 r s)
  rw [thirdPartial_def, eventuallyEq_partialDeriv_eq hev]
  exact partialDeriv_sub ((contDiffAt_secondPartial hF (m := 1) (by norm_num) r s).differentiableAt
    one_ne_zero) ((contDiffAt_secondPartial hG (m := 1) (by norm_num) r s).differentiableAt
    one_ne_zero) k

/-- Negation rule for `thirdPartial`. -/
theorem thirdPartial_neg (F : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) (k r s : Fin n) :
    thirdPartial k r s (fun y ↦ -F y) x = -thirdPartial k r s F x := by
  rw [thirdPartial_def, show secondPartial r s (fun y ↦ -F y) = fun y ↦ -secondPartial r s F y from
    funext fun y ↦ secondPartial_neg F y r s, partialDeriv_neg, thirdPartial_def]

/-- Constant scalar multiplication rule for `thirdPartial`. -/
theorem thirdPartial_const_mul (c : ℂ) (F : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) (k r s : Fin n) :
    thirdPartial k r s (fun y ↦ c * F y) x = c * thirdPartial k r s F x := by
  rw [thirdPartial_def, show secondPartial r s (fun y ↦ c * F y) =
    fun y ↦ c * secondPartial r s F y from funext fun y ↦ secondPartial_const_mul c F y r s,
    partialDeriv_const_mul, thirdPartial_def]

/-- Finite-sum rule for `thirdPartial` for $C^3$ summands. -/
theorem thirdPartial_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℂ) → ℂ) {x : Fin n → ℂ}
    (hf : ∀ a ∈ s, ContDiffAt ℂ 3 (f a) x) (k r t : Fin n) :
    thirdPartial k r t (fun y ↦ ∑ a ∈ s, f a y) x = ∑ a ∈ s, thirdPartial k r t (f a) x := by
  have hev : secondPartial r t (fun y ↦ ∑ a ∈ s, f a y) =ᶠ[𝓝 x]
      fun y ↦ ∑ a ∈ s, secondPartial r t (f a) y :=
    (s.eventually_all.2 fun a ha ↦ contDiffAt_three_ev (hf a ha)).mono fun _ hy ↦
      secondPartial_sum s f hy r t
  rw [thirdPartial_def, eventuallyEq_partialDeriv_eq hev]
  exact partialDeriv_sum s (fun a ↦ secondPartial r t (f a))
    (fun a ha ↦ (contDiffAt_secondPartial (hf a ha) (m := 1) (by norm_num) r t).differentiableAt
      one_ne_zero) k

/-- Additivity of `thirdDerivMatrix` for $C^3$ functions. -/
theorem thirdDerivMatrix_add {F G : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hF : ContDiffAt ℂ 3 F x) (hG : ContDiffAt ℂ 3 G x) (k : Fin n) :
    thirdDerivMatrix (fun y ↦ F y + G y) k x = thirdDerivMatrix F k x + thirdDerivMatrix G k x := by
  ext r s; simp [thirdPartial_add hF hG]

/-- Subtraction rule for `thirdDerivMatrix` for $C^3$ functions. -/
theorem thirdDerivMatrix_sub {F G : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hF : ContDiffAt ℂ 3 F x) (hG : ContDiffAt ℂ 3 G x) (k : Fin n) :
    thirdDerivMatrix (fun y ↦ F y - G y) k x = thirdDerivMatrix F k x - thirdDerivMatrix G k x := by
  ext r s; simp [thirdPartial_sub hF hG]

/-- Negation rule for `thirdDerivMatrix`. -/
theorem thirdDerivMatrix_neg (F : (Fin n → ℂ) → ℂ) (k : Fin n) (x : Fin n → ℂ) :
    thirdDerivMatrix (fun y ↦ -F y) k x = -thirdDerivMatrix F k x := by
  ext r s; simp [thirdPartial_neg]

/-- Constant scalar multiplication rule for `thirdDerivMatrix`. -/
theorem thirdDerivMatrix_const_mul (c : ℂ) (F : (Fin n → ℂ) → ℂ) (k : Fin n) (x : Fin n → ℂ) :
    thirdDerivMatrix (fun y ↦ c * F y) k x = c • thirdDerivMatrix F k x := by
  ext r s; simp [thirdPartial_const_mul]

/-- Finite-sum rule for `thirdDerivMatrix` for $C^3$ summands. -/
theorem thirdDerivMatrix_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℂ) → ℂ) {x : Fin n → ℂ}
    (hf : ∀ a ∈ s, ContDiffAt ℂ 3 (f a) x) (k : Fin n) :
    thirdDerivMatrix (fun y ↦ ∑ a ∈ s, f a y) k x = ∑ a ∈ s, thirdDerivMatrix (f a) k x := by
  ext r s'; simp [thirdPartial_sum s f hf, Matrix.sum_apply]

/-- Schwarz symmetry of second complex partial derivatives at a $C^2$ point. -/
theorem secondPartial_comm {F : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hF : ContDiffAt ℂ 2 F x) (i j : Fin n) : secondPartial i j F x = secondPartial j i F x := by
  rw [secondPartial_def, secondPartial_def]
  simp only [TauCeti.partialDeriv_apply, TauCeti.partialDeriv_def]
  exact TauCeti.fderiv_fderiv_apply_comm hF (by simp) (Pi.single j 1) (Pi.single i 1)

/-- Symmetry of third partial derivatives in the first two indices on an open $C^3$ set. -/
theorem thirdPartial_comm_fst_snd {F : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hF : ContDiffOn ℂ 3 F U) (hU : IsOpen U) {x : Fin n → ℂ} (hx : x ∈ U) (k r s : Fin n) :
    thirdPartial k r s F x = thirdPartial r k s F x :=
  secondPartial_comm (contDiffAt_partialDeriv (hF.contDiffAt (hU.mem_nhds hx))
    (m := 2) (by norm_num) s) k r

/-- Symmetry of third partial derivatives in the last two indices on an open $C^3$ set. -/
theorem thirdPartial_comm_snd_thd {F : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hF : ContDiffOn ℂ 3 F U) (hU : IsOpen U) {x : Fin n → ℂ} (hx : x ∈ U) (k r s : Fin n) :
    thirdPartial k r s F x = thirdPartial k s r F x := by
  have hev : secondPartial r s F =ᶠ[𝓝 x] secondPartial s r F :=
    (contDiffAt_three_ev (hF.contDiffAt (hU.mem_nhds hx))).mono fun _ hy ↦
      secondPartial_comm hy r s
  exact eventuallyEq_partialDeriv_eq hev k

/-- Symmetry of third partial derivatives in the first and third indices on an open $C^3$ set. -/
theorem thirdPartial_comm_fst_thd {F : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hF : ContDiffOn ℂ 3 F U) (hU : IsOpen U) {x : Fin n → ℂ} (hx : x ∈ U) (k r s : Fin n) :
    thirdPartial k r s F x = thirdPartial s r k F x :=
  (thirdPartial_comm_fst_snd hF hU hx k r s).trans
    ((thirdPartial_comm_snd_thd hF hU hx r k s).trans (thirdPartial_comm_fst_snd hF hU hx r s k))

/-! #### Chain-rule helpers -/

/-- Smoothness of composition with an affine complex linear functional. -/
theorem contDiffAt_comp_linear {m : ℕ∞ω} (L : (Fin n → ℂ) →ₗ[ℂ] ℂ) (c : ℂ) {φ : ℂ → ℂ}
    {x : Fin n → ℂ} (hφ : ContDiffAt ℂ m φ (L x + c)) :
    ContDiffAt ℂ m (fun y ↦ φ (L y + c)) x :=
  hφ.comp x (L.toContinuousLinearMap.contDiff.contDiffAt.add contDiffAt_const)

/-- First partial derivative of a composition with a linear functional given `HasDerivAt`. -/
theorem partialDeriv_comp_linear_of_hasDerivAt (L : (Fin n → ℂ) →ₗ[ℂ] ℂ) (c : ℂ) {φ : ℂ → ℂ}
    {φ' : ℂ} {x : Fin n → ℂ} (hφ : HasDerivAt φ φ' (L x + c)) (i : Fin n) :
    partialDeriv i (fun y ↦ φ (L y + c)) x = L (Pi.single i 1) * φ' := by
  have hL : HasFDerivAt (fun y : Fin n → ℂ ↦ L y + c) L.toContinuousLinearMap x :=
    L.toContinuousLinearMap.hasFDerivAt.add_const c
  change partialDeriv i (φ ∘ fun y : Fin n → ℂ ↦ L y + c) x = _
  rw [hasFDerivAt_partialDeriv_eq (hφ.comp_hasFDerivAt x hL)]; simp [mul_comm]

private lemma partialDeriv_comp_linear_ev (L : (Fin n → ℂ) →ₗ[ℂ] ℂ) (c : ℂ)
    {φ : ℂ → ℂ} {x : Fin n → ℂ} (hφ : ContDiffAt ℂ 1 φ (L x + c)) (i : Fin n) :
    partialDeriv i (fun y ↦ φ (L y + c)) =ᶠ[𝓝 x] fun y ↦ L (Pi.single i 1) * deriv φ (L y + c) :=
  ((L.toContinuousLinearMap.continuous.continuousAt.add continuousAt_const).eventually
    (hφ.eventually (by simp))).mono fun _ hy ↦
    partialDeriv_comp_linear_of_hasDerivAt L c (hy.differentiableAt one_ne_zero).hasDerivAt i

/-- Second partial derivative of a composition with an affine complex linear functional. -/
theorem secondPartial_comp_linear (L : (Fin n → ℂ) →ₗ[ℂ] ℂ) (c : ℂ) {φ : ℂ → ℂ}
    {x : Fin n → ℂ} (hφ : ContDiffAt ℂ 2 φ (L x + c)) (i j : Fin n) :
    secondPartial i j (fun y ↦ φ (L y + c)) x =
      L (Pi.single i 1) * L (Pi.single j 1) * deriv (deriv φ) (L x + c) := by
  have hd1 : ContDiffAt ℂ 1 (deriv φ) (L x + c) := by
    rw [show deriv φ = fun z ↦ fderiv ℂ φ z 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
    exact (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  rw [secondPartial_def,
    eventuallyEq_partialDeriv_eq (partialDeriv_comp_linear_ev L c (hφ.of_le (by norm_num)) j),
    partialDeriv_const_mul,
    partialDeriv_comp_linear_of_hasDerivAt L c (hd1.differentiableAt one_ne_zero).hasDerivAt i]
  ring

/-- Third partial derivative of a composition with an affine complex linear functional. -/
theorem thirdPartial_comp_linear (L : (Fin n → ℂ) →ₗ[ℂ] ℂ) (c : ℂ) {φ : ℂ → ℂ}
    {x : Fin n → ℂ} (hφ : ContDiffAt ℂ 3 φ (L x + c)) (k r s : Fin n) :
    thirdPartial k r s (fun y ↦ φ (L y + c)) x =
      L (Pi.single k 1) * L (Pi.single r 1) * L (Pi.single s 1) *
        iteratedDeriv 3 φ (L x + c) := by
  have hev : secondPartial r s (fun y ↦ φ (L y + c)) =ᶠ[𝓝 x]
      fun y ↦ L (Pi.single r 1) * L (Pi.single s 1) * deriv (deriv φ) (L y + c) :=
    ((L.toContinuousLinearMap.continuous.continuousAt.add continuousAt_const).eventually
      ((hφ.of_le (m := 2) (by norm_num)).eventually (by norm_num))).mono fun _ hy ↦
      secondPartial_comp_linear L c hy r s
  have hfd1 : ContDiffAt ℂ 2 (deriv φ) (L x + c) := by
    rw [show deriv φ = fun z ↦ fderiv ℂ φ z 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
    exact (hφ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hd2 : ContDiffAt ℂ 1 (deriv (deriv φ)) (L x + c) := by
    rw [show deriv (deriv φ) = fun z ↦ fderiv ℂ (deriv φ) z 1 from
      funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
    exact (hfd1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  rw [thirdPartial_def, eventuallyEq_partialDeriv_eq hev, partialDeriv_const_mul,
    partialDeriv_comp_linear_of_hasDerivAt L c (hd2.differentiableAt one_ne_zero).hasDerivAt k,
    iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]; ring

/-- Chain rule for `TauCeti.partialDeriv` of `g ∘ T` with differentiable `T`. -/
theorem partialDeriv_comp_map {m : ℕ} {T : (Fin n → ℂ) → (Fin m → ℂ)} {g : (Fin m → ℂ) → ℂ}
    {x : Fin n → ℂ} (hT : DifferentiableAt ℂ T x) (hg : DifferentiableAt ℂ g (T x)) (k : Fin n) :
    partialDeriv k (fun y ↦ g (T y)) x =
      ∑ l : Fin m, fderiv ℂ T x (Pi.single k 1) l * partialDeriv l g (T x) := by
  change partialDeriv k (g ∘ T) x = _
  rw [hasFDerivAt_partialDeriv_eq (hg.hasFDerivAt.comp x hT.hasFDerivAt),
    ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum_partialDeriv]

/-- First partial derivative of a composition with an affine map `A x + v`. -/
theorem partialDeriv_comp_affine {m : ℕ} (A : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (v : Fin m → ℂ)
    {F : (Fin m → ℂ) → ℂ} {x : Fin n → ℂ} (hF : DifferentiableAt ℂ F (A x + v)) (i : Fin n) :
    partialDeriv i (fun y ↦ F (A y + v)) x =
      ∑ a : Fin m, A (Pi.single i 1) a * partialDeriv a F (A x + v) := by
  have hA : HasFDerivAt (fun y : Fin n → ℂ ↦ A y + v) A.toContinuousLinearMap x :=
    A.toContinuousLinearMap.hasFDerivAt.add_const v
  rw [partialDeriv_comp_map hA.differentiableAt hF i, hA.fderiv]; rfl

/-- Second partial derivative of a composition with an affine map `A x + v`. -/
theorem secondPartial_comp_affine {m : ℕ} (A : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (v : Fin m → ℂ)
    {F : (Fin m → ℂ) → ℂ} {x : Fin n → ℂ} (hF : ContDiffAt ℂ 2 F (A x + v)) (i j : Fin n) :
    secondPartial i j (fun y ↦ F (A y + v)) x =
      ∑ a : Fin m, ∑ b : Fin m,
        A (Pi.single i 1) a * A (Pi.single j 1) b * secondPartial a b F (A x + v) := by
  have hev : partialDeriv j (fun y ↦ F (A y + v)) =ᶠ[𝓝 x]
      fun y ↦ ∑ b : Fin m, A (Pi.single j 1) b * partialDeriv b F (A y + v) :=
    ((A.toContinuousLinearMap.continuous.continuousAt.add continuousAt_const).eventually
      (contDiffAt_two_ev hF)).mono fun _ hy ↦ partialDeriv_comp_affine A v hy j
  have hdiff : ∀ b ∈ (Finset.univ : Finset (Fin m)),
      DifferentiableAt ℂ (fun y ↦ A (Pi.single j 1) b * partialDeriv b F (A y + v)) x := fun b _ ↦
    (((contDiffAt_partialDeriv hF (m := 1) (by norm_num) b).differentiableAt one_ne_zero).comp x
      (A.toContinuousLinearMap.differentiableAt.add_const v :
        DifferentiableAt ℂ (fun y ↦ A y + v) x)).const_mul _
  rw [secondPartial_def, eventuallyEq_partialDeriv_eq hev, partialDeriv_sum Finset.univ _ hdiff,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [partialDeriv_const_mul, partialDeriv_comp_affine A v
    ((contDiffAt_partialDeriv hF (m := 1) (by norm_num) a).differentiableAt one_ne_zero) i,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [secondPartial_def]; ring

/-- Third partial derivative of a composition with an affine map `A x + v`. -/
theorem thirdPartial_comp_affine {m : ℕ} (A : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (v : Fin m → ℂ)
    {F : (Fin m → ℂ) → ℂ} {x : Fin n → ℂ} (hF : ContDiffAt ℂ 3 F (A x + v)) (k r s : Fin n) :
    thirdPartial k r s (fun y ↦ F (A y + v)) x =
      ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
        A (Pi.single k 1) a * A (Pi.single r 1) b * A (Pi.single s 1) c *
          thirdPartial a b c F (A x + v) := by
  have hev : secondPartial r s (fun y ↦ F (A y + v)) =ᶠ[𝓝 x]
      fun y ↦ ∑ b : Fin m, ∑ c : Fin m,
        A (Pi.single r 1) b * A (Pi.single s 1) c * secondPartial b c F (A y + v) :=
    ((A.toContinuousLinearMap.continuous.continuousAt.add continuousAt_const).eventually
      (contDiffAt_three_ev hF)).mono fun _ hy ↦ secondPartial_comp_affine A v hy r s
  have hdiff2 : ∀ b c : Fin m, DifferentiableAt ℂ (fun y ↦
      A (Pi.single r 1) b * A (Pi.single s 1) c * secondPartial b c F (A y + v)) x := fun b c ↦
    (((contDiffAt_secondPartial hF (m := 1) (by norm_num) b c).differentiableAt one_ne_zero).comp x
      (A.toContinuousLinearMap.differentiableAt.add_const v :
        DifferentiableAt ℂ (fun y ↦ A y + v) x)).const_mul _
  rw [thirdPartial_def, eventuallyEq_partialDeriv_eq hev,
    partialDeriv_sum Finset.univ _ (fun b _ ↦ DifferentiableAt.fun_sum fun c _ ↦ hdiff2 b c)]
  simp_rw [partialDeriv_sum Finset.univ _ (fun c _ ↦ hdiff2 _ c), partialDeriv_const_mul,
    partialDeriv_comp_affine A v
      ((contDiffAt_secondPartial hF (m := 1) (by norm_num) _ _).differentiableAt one_ne_zero) k,
    Finset.mul_sum]
  calc ∑ b : Fin m, ∑ c : Fin m, ∑ a : Fin m, A (Pi.single r 1) b * A (Pi.single s 1) c *
        (A (Pi.single k 1) a * partialDeriv a (secondPartial b c F) (A x + v))
      = ∑ b : Fin m, ∑ a : Fin m, ∑ c : Fin m, A (Pi.single k 1) a * A (Pi.single r 1) b *
          A (Pi.single s 1) c * thirdPartial a b c F (A x + v) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [thirdPartial_def]; ring)
    _ = _ := Finset.sum_comm

/-- Third partial derivative of a composition with an invertible affine map `A x + v`. -/
theorem thirdPartial_comp_linearEquiv (A : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (v : Fin n → ℂ)
    {F : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ} (hF : ContDiffAt ℂ 3 F (A x + v)) (k r s : Fin n) :
    thirdPartial k r s (fun y ↦ F (A y + v)) x =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        A (Pi.single k 1) a * A (Pi.single r 1) b * A (Pi.single s 1) c *
          thirdPartial a b c F (A x + v) :=
  thirdPartial_comp_affine (A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) v hF k r s

/-- Transformation of `thirdDerivMatrix` under an affine change of coordinates. -/
theorem thirdDerivMatrix_comp_affine {m : ℕ} (A : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (v : Fin m → ℂ)
    {F : (Fin m → ℂ) → ℂ} {x : Fin n → ℂ} (hF : ContDiffAt ℂ 3 F (A x + v)) (k : Fin n) :
    let M : Matrix (Fin m) (Fin n) ℂ := LinearMap.toMatrix' A
    thirdDerivMatrix (fun y ↦ F (A y + v)) k x =
      ∑ a : Fin m, M a k • (Mᵀ * thirdDerivMatrix F a (A x + v) * M) := by
  intro M; ext r s; rw [thirdDerivMatrix_apply, thirdPartial_comp_affine A v hF]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    thirdDerivMatrix_apply, smul_eq_mul, M, LinearMap.toMatrix'_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

end ComplexPartialCalculus

end Papers.arxiv_2407_20349
