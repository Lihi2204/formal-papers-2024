module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuka Hashimoto, Masahiro Ikeda, Hachem
   Kadri, "$C^*$-Algebraic Machine Learning: Moving in a New Direction", arXiv:2402.02637 (v2),
   https://arxiv.org/abs/2402.02637. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02637.CStarPrelims
public import Mathlib.Analysis.CStarAlgebra.Module.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Right Hilbert $C^*$-Modules

This module formalizes Section 4 (Definitions 4.1–4.4) of Hashimoto, Ikeda, and Kadri
(`arXiv:2402.02637v2`) on canonical `Mathlib` carriers under standard Lean axioms:

- **Right $C^*$-modules**: bridges Mathlib's `CStarModule Aᵐᵒᵖ M` with right
  $\mathcal{A}$-multiplication `rightAct u c`, $\mathcal{A}$-valued inner product `rightInner u v`,
  $\mathcal{A}$-valued absolute value `modAbs u`, the norm identity
  $\|u\| = \|\,|u|_{\mathcal{M}}\,\|$, Cauchy–Schwarz, and completeness (`IsHilbertCStarModule`).
-/
public section

open scoped ComplexOrder

namespace Papers.arxiv_2402_02637

/-! ### Right Hilbert $C^*$-Modules -/

section RightHilbertCStarModule

/-- Right multiplication $u c$ of an element $u \in \mathcal{M}$ by $c \in \mathcal{A}$, realized
via the left action of the opposite algebra $\mathcal{A}^{\mathrm{op}}$. -/
@[expose]
def rightAct {A M : Type*} [SMul Aᵐᵒᵖ M] (u : M) (c : A) : M :=
  MulOpposite.op c • u

/-- Right-$\mathcal{A}$-linear $\mathcal{A}$-valued inner product
$\langle u, v \rangle_{\mathcal{M}}$ unwrapped from `CStarModule Aᵐᵒᵖ M`. -/
@[expose]
def rightInner {A M : Type*} [Inner Aᵐᵒᵖ M] (u v : M) : A :=
  MulOpposite.unop (inner Aᵐᵒᵖ u v)

/-- Definitional unfolding of `rightAct`. -/
theorem rightAct_def {A M : Type*} [SMul Aᵐᵒᵖ M] (u : M) (c : A) :
    rightAct u c = MulOpposite.op c • u := by
  unfold rightAct; rfl

/-- Definitional unfolding of `rightInner`. -/
theorem rightInner_def {A M : Type*} [Inner Aᵐᵒᵖ M] (u v : M) :
    rightInner (A := A) u v = MulOpposite.unop (inner Aᵐᵒᵖ u v) := by
  unfold rightInner; rfl

section RightModuleLaws

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module Aᵐᵒᵖ M]

/-- Right $\mathcal{A}$-multiplication distributes over addition in the module:
$(u + v) c = u c + v c$. -/
@[simp]
theorem rightAct_add_left (u v : M) (c : A) :
    rightAct (u + v) c = rightAct u c + rightAct v c := smul_add (MulOpposite.op c) u v

/-- Right $\mathcal{A}$-multiplication distributes over addition in the algebra:
$u (c + d) = u c + u d$. -/
@[simp]
theorem rightAct_add_right (u : M) (c d : A) :
    rightAct u (c + d) = rightAct u c + rightAct u d := by
  simp only [rightAct_def, MulOpposite.op_add, add_smul]

/-- Right $\mathcal{A}$-multiplication is associative: $u (c d) = (u c) d$. -/
@[simp]
theorem rightAct_mul (u : M) (c d : A) : rightAct u (c * d) = rightAct (rightAct u c) d := by
  simp only [rightAct_def, MulOpposite.op_mul, mul_smul]

/-- Right multiplication by $1 \in \mathcal{A}$ is the identity: $u \cdot 1 = u$. -/
@[simp]
theorem rightAct_one (u : M) : rightAct u (1 : A) = u := by
  simp only [rightAct_def, MulOpposite.op_one, one_smul]

/-- Right multiplication of $0 \in \mathcal{M}$ is $0$: $0 \cdot c = 0$. -/
@[simp]
theorem rightAct_zero_left (c : A) : rightAct (0 : M) c = 0 := smul_zero (MulOpposite.op c)

/-- Right multiplication by $0 \in \mathcal{A}$ is $0$: $u \cdot 0 = 0$. -/
@[simp]
theorem rightAct_zero_right (u : M) : rightAct u (0 : A) = 0 := by
  simp only [rightAct_def, MulOpposite.op_zero, zero_smul]

end RightModuleLaws

section RightInnerLaws

variable {A M : Type*} [CStarAlgebra A] [PartialOrder Aᵐᵒᵖ]
  [NormedAddCommGroup M] [NormedSpace ℂ M] [Module Aᵐᵒᵖ M] [CStarModule Aᵐᵒᵖ M]

/-- Right additivity of the $\mathcal{A}$-valued inner product:
$\langle u, v + w \rangle_{\mathcal{M}} = \langle u, v \rangle_{\mathcal{M}} +
\langle u, w \rangle_{\mathcal{M}}$. -/
theorem rightInner_add_right (u v w : M) :
    rightInner (A := A) u (v + w) = rightInner (A := A) u v + rightInner (A := A) u w := by
  simp only [rightInner_def, CStarModule.inner_add_right, MulOpposite.unop_add]

/-- Right $\mathcal{A}$-linearity of the $\mathcal{A}$-valued inner product:
$\langle u, v c \rangle_{\mathcal{M}} = \langle u, v \rangle_{\mathcal{M}} c$. -/
theorem rightInner_rightAct_right (u v : M) (c : A) :
    rightInner u (rightAct v c) = rightInner u v * c := by
  simp only [rightInner_def, rightAct_def, CStarModule.inner_op_smul_right,
    MulOpposite.unop_mul, MulOpposite.unop_op]

/-- Combined right $\mathcal{A}$-linearity:
$\langle u, v c + w d \rangle_{\mathcal{M}} = \langle u, v \rangle_{\mathcal{M}} c +
\langle u, w \rangle_{\mathcal{M}} d$. -/
theorem rightInner_rightAct_add_right (u v w : M) (c d : A) :
    rightInner u (rightAct v c + rightAct w d) = rightInner u v * c + rightInner u w * d := by
  rw [rightInner_add_right, rightInner_rightAct_right, rightInner_rightAct_right]

/-- Right $\mathbb{C}$-linearity of the $\mathcal{A}$-valued inner product:
$\langle u, z \cdot v \rangle_{\mathcal{M}} = z \cdot \langle u, v \rangle_{\mathcal{M}}$. -/
theorem rightInner_smul_right_complex (z : ℂ) (u v : M) :
    rightInner (A := A) u (z • v) = z • rightInner (A := A) u v := by
  simp only [rightInner_def, CStarModule.inner_smul_right_complex, MulOpposite.unop_smul]

/-- Conjugate symmetry of the $\mathcal{A}$-valued inner product:
$\langle v, u \rangle_{\mathcal{M}} = \langle u, v \rangle_{\mathcal{M}}^*$. -/
theorem rightInner_symm (v u : M) : rightInner (A := A) v u = star (rightInner (A := A) u v) := by
  rw [rightInner_def, rightInner_def, ← CStarModule.star_inner (A := Aᵐᵒᵖ), MulOpposite.unop_star]

/-- Left additivity of the $\mathcal{A}$-valued inner product:
$\langle u + v, w \rangle_{\mathcal{M}} = \langle u, w \rangle_{\mathcal{M}} +
\langle v, w \rangle_{\mathcal{M}}$. -/
theorem rightInner_add_left (u v w : M) :
    rightInner (A := A) (u + v) w = rightInner (A := A) u w + rightInner (A := A) v w := by
  simp only [rightInner_def, CStarModule.inner_add_left, MulOpposite.unop_add]

/-- Left conjugate-$\mathcal{A}$-linearity of the $\mathcal{A}$-valued inner product:
$\langle u c, v \rangle_{\mathcal{M}} = c^* \langle u, v \rangle_{\mathcal{M}}$. -/
theorem rightInner_rightAct_left (u v : M) (c : A) :
    rightInner (rightAct u c) v = star c * rightInner u v := by
  simp only [rightInner_def, rightAct_def, CStarModule.inner_op_smul_left,
    MulOpposite.unop_mul, MulOpposite.unop_star, MulOpposite.unop_op]

/-- Left conjugate-$\mathbb{C}$-linearity of the $\mathcal{A}$-valued inner product:
$\langle z \cdot u, v \rangle_{\mathcal{M}} =
\overline{z} \cdot \langle u, v \rangle_{\mathcal{M}}$. -/
theorem rightInner_smul_left_complex (z : ℂ) (u v : M) :
    rightInner (A := A) (z • u) v = star z • rightInner (A := A) u v := by
  simp only [rightInner_def, CStarModule.inner_smul_left_complex, MulOpposite.unop_smul]

/-- Definiteness of the $\mathcal{A}$-valued inner product:
$\langle u, u \rangle_{\mathcal{M}} = 0 \iff u = 0$. -/
theorem rightInner_self_eq_zero_iff (u : M) : rightInner (A := A) u u = 0 ↔ u = 0 := by
  rw [rightInner_def (A := A), MulOpposite.unop_eq_zero_iff, CStarModule.inner_self]

/-- The $\mathcal{A}$-valued absolute value
$|u|_{\mathcal{M}} = \langle u, u \rangle_{\mathcal{M}}^{1/2}$ defined via the continuous
functional calculus on $\langle u, u \rangle_{\mathcal{M}} \ge_{\mathcal{A}} 0$. -/
noncomputable def modAbs (u : M) : A :=
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  CFC.sqrt (rightInner (A := A) u u)

/-- The $\mathcal{A}$-valued absolute value $|u|_{\mathcal{M}}$ is positive in $\mathcal{A}$. -/
theorem modAbs_isPositiveElem (u : M) : IsPositiveElem (modAbs (A := A) u) := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  exact (isPositiveElem_iff_spectralNonneg _).mpr (CFC.sqrt_nonneg (rightInner (A := A) u u))

/-- Uniqueness of the $\mathcal{A}$-valued absolute value: $|u|_{\mathcal{M}}$ is the unique
positive element $d \in \mathcal{A}_+$ satisfying $d^2 = \langle u, u \rangle_{\mathcal{M}}$. -/
theorem modAbs_unique {u : M} {d : A} (hd : IsPositiveElem d)
    (hsq : d * d = rightInner (A := A) u u) :
    d = modAbs (A := A) u := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  have hd0 : (0 : A) ≤ d := (isPositiveElem_iff_spectralNonneg d).mp hd
  exact (CFC.sqrt_unique hsq hd0).symm

variable [StarOrderedRing Aᵐᵒᵖ]

/-- Positivity of the self-inner product: $\langle u, u \rangle_{\mathcal{M}} \in \mathcal{A}_+$. -/
theorem isPositiveElem_rightInner_self (u : M) :
    IsPositiveElem (rightInner (A := A) u u) := by
  have hnonneg : (0 : Aᵐᵒᵖ) ≤ inner Aᵐᵒᵖ u u := CStarModule.inner_self_nonneg
  obtain ⟨d, hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hnonneg
  refine (isPositiveElem_iff).mpr ⟨star (MulOpposite.unop d), ?_⟩
  have hunop : rightInner (A := A) u u = MulOpposite.unop (star d * d) :=
    congrArg MulOpposite.unop hd
  rw [hunop, MulOpposite.unop_mul, MulOpposite.unop_star, star_star]

/-- The square of the $\mathcal{A}$-valued absolute value equals the self-inner product:
$|u|_{\mathcal{M}}^2 = \langle u, u \rangle_{\mathcal{M}}$. -/
theorem modAbs_sq (u : M) :
    modAbs (A := A) u * modAbs (A := A) u = rightInner (A := A) u u := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  have hnonneg : (0 : A) ≤ rightInner (A := A) u u :=
    (isPositiveElem_iff_spectralNonneg _).mp (isPositiveElem_rightInner_self u)
  exact CFC.sqrt_mul_sqrt_self (rightInner (A := A) u u) hnonneg

/-- The norm on $\mathcal{M}$ agrees with the $C^*$-norm of the $\mathcal{A}$-valued absolute
value: $\|u\|_{\mathcal{M}} = \|\,|u|_{\mathcal{M}}\,\|_{\mathcal{A}}$. -/
theorem norm_eq_norm_modAbs (u : M) : ‖u‖ = ‖modAbs (A := A) u‖ := by
  have hsa : IsSelfAdjoint (modAbs (A := A) u) := (modAbs_isPositiveElem u).isSelfAdjoint
  have h1 : star (modAbs (A := A) u) * modAbs (A := A) u = rightInner (A := A) u u := by
    rw [hsa.star_eq, modAbs_sq]
  have hsq : ‖u‖ * ‖u‖ = ‖modAbs (A := A) u‖ * ‖modAbs (A := A) u‖ := by
    rw [← sq, CStarModule.norm_sq_eq Aᵐᵒᵖ, ← MulOpposite.norm_unop (inner Aᵐᵒᵖ u u),
      ← rightInner_def, ← h1, CStarRing.norm_star_mul_self]
  nlinarith [norm_nonneg u, norm_nonneg (modAbs (A := A) u)]

/-- Cauchy–Schwarz inequality for right Hilbert $C^*$-modules:
$\|\langle u, v \rangle_{\mathcal{M}}\|_{\mathcal{A}} \le
\|u\|_{\mathcal{M}} \|v\|_{\mathcal{M}}$. -/
theorem norm_rightInner_le (u v : M) : ‖rightInner (A := A) u v‖ ≤ ‖u‖ * ‖v‖ :=
  (MulOpposite.norm_unop _).trans_le (CStarModule.norm_inner_le M)

omit [StarOrderedRing Aᵐᵒᵖ] in
/-- Submultiplicativity of the right $\mathcal{A}$-action with respect to norms:
$\|u c\|_{\mathcal{M}} \le \|u\|_{\mathcal{M}} \|c\|_{\mathcal{A}}$. -/
theorem norm_rightAct_le (u : M) (c : A) : ‖rightAct u c‖ ≤ ‖u‖ * ‖c‖ := by
  have hsq : ‖rightAct u c‖ ^ 2 ≤ (‖u‖ * ‖c‖) ^ 2 := by
    calc ‖rightAct u c‖ ^ 2
        = ‖rightInner (A := A) (rightAct u c) (rightAct u c)‖ := by
          rw [CStarModule.norm_sq_eq (x := rightAct u c) Aᵐᵒᵖ, rightInner_def (A := A),
            MulOpposite.norm_unop]
      _ = ‖star c * (rightInner (A := A) u u * c)‖ := by
          rw [rightInner_rightAct_left, rightInner_rightAct_right]
      _ ≤ ‖star c‖ * (‖rightInner (A := A) u u‖ * ‖c‖) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ = (‖u‖ * ‖c‖) ^ 2 := by
          rw [norm_star, rightInner_def (A := A), MulOpposite.norm_unop,
            ← CStarModule.norm_sq_eq (x := u) Aᵐᵒᵖ]; ring
  nlinarith [norm_nonneg (rightAct u c), mul_nonneg (norm_nonneg u) (norm_nonneg c)]

end RightInnerLaws

/-- A right $C^*$-module equipped with an $\mathcal{A}$-valued inner product is a **Hilbert
$C^*$-module** when it is complete with respect to its induced uniformity. -/
def IsHilbertCStarModule (M : Type*) [UniformSpace M] : Prop :=
  CompleteSpace M

/-- Characterization of `IsHilbertCStarModule` as completeness. -/
@[simp]
theorem isHilbertCStarModule_iff (M : Type*) [UniformSpace M] :
    IsHilbertCStarModule M ↔ CompleteSpace M := by
  unfold IsHilbertCStarModule; rfl

end RightHilbertCStarModule

end Papers.arxiv_2402_02637
