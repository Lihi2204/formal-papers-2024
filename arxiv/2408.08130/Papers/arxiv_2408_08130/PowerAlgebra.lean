module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Briec, Stéphane Mussard, Paola
   Ravelojaona, "Kolm-Pollack Form, Translation Homotheticity and Tropical Limit of Production
   Technologies", arXiv:2408.08130, https://arxiv.org/abs/2408.08130. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.TransferInstance
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Topology.Order.WithTop
public import Papers.arxiv_2408_08130.QuantizedDistance

/-!
# Power-Mean Field/Vector-Space Structures and Finite Kolm–Pollack Dequantization Limits

Formalization of the algebraic field and vector-space structures of Section 3.1 (both $\alpha > 0$
on $\mathbb{R}$, $\mathbb{R}^d$ and $\alpha < 0$ on
$K = \{\infty\} \cup \mathbb{R} \setminus \{0\}$, $K^d$, together with the composition law
$\phi_\alpha = \phi_{-1} \circ \phi_{|\alpha|}$) and the $\ell$-ary Kolm–Pollack dequantization
limit equations of Section 3.3 of Walter Briec, Stéphane Mussard, and Paola Ravelojaona,
*Kolm-Pollack Form, Translation Homotheticity and Tropical Limit of Production Technologies*
(`arXiv:2408.08130`, CC BY 4.0), in Lean under standard Lean axioms.

## Main declarations

- `powerIsoEquiv`, `phiMapEquiv`, `PhiScalar`, `PhiVec`, `phiScalarRingEquiv`, `phiVecLinearEquiv`:
  scalar field $(\mathbb{R}, \stackrel{\alpha}{+}, \cdot)$ and vector space
  $(\mathbb{R}^d, \stackrel{\alpha}{+}, \cdot)$ for $\alpha > 0$, together with ring and linear
  isomorphisms to $\mathbb{R}$ and $\mathbb{R}^d$.
- `SignedInvReal`, `negPowerIso`, `negPowerInvIso`, `negPowerIsoEquiv`, `negPhiMap`,
  `negPhiMapEquiv`, `NegPhiScalar`, `NegPhiVec`, `negPhiScalarRingEquiv`, `negPhiVecLinearEquiv`:
  extended domain $K = \{\infty\} \cup \mathbb{R} \setminus \{0\}$, bijection
  $\varphi_\alpha : K \to \mathbb{R}$ for $\alpha < 0$, and induced scalar field and vector-space
  structures on $K$ and $K^d$.
- `powerIso_neg_eq_comp_abs`, `phiMap_neg_eq_comp_abs`, `negPowerIso_eq_neg_one_comp_abs`,
  `negPhiMap_eq_neg_one_comp_abs`: the Section 3.1 composition law
  $\phi_\alpha = \phi_{-1} \circ \phi_{|\alpha|}$ for $\alpha < 0$.
- `tendsto_kpSumBot_atTop`, `tendsto_kpSumBot_shift_atTop`, `tendsto_kpSumTop_atBot`,
  `tendsto_kpSumTop_shift_atBot`: $\ell$-ary Kolm–Pollack sum dequantization limits in
  $\mathbb{M}_\infty = \mathbb{R} \cup \{-\infty\}$ (`WithBot ℝ`) as $\alpha \to +\infty$ and in
  $\mathbb{M}_{-\infty} = \mathbb{R} \cup \{+\infty\}$ (`WithTop ℝ`) as $\alpha \to -\infty$.

## Source correspondence

- §3.1 ($\alpha > 0$ field and vector space): `PhiScalar`, `PhiVec`, `phiScalarRingEquiv`,
  `phiVecLinearEquiv`.
- §3.1 ($\alpha < 0$ bijection on $K = \{\infty\} \cup \mathbb{R} \setminus \{0\}$, field and
  vector space on $K, K^d$, and $\phi_\alpha = \phi_{-1}(\phi_{|\alpha|})$): `SignedInvReal`,
  `negPowerIsoEquiv`, `NegPhiScalar`, `NegPhiVec`, `negPhiScalarRingEquiv`, `negPhiVecLinearEquiv`,
  `phiMap_neg_eq_comp_abs`, `negPhiMap_eq_neg_one_comp_abs`.
- §3.3 ($\ell$-ary dequantization limits as $\alpha \to \pm\infty$): `tendsto_kpSumBot_atTop`,
  `tendsto_kpSumBot_shift_atTop`, `tendsto_kpSumTop_atBot`, `tendsto_kpSumTop_shift_atBot`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2408_08130

/-! ### Part 1: Positive-$\alpha$ Scalar Field $(\mathbb{R}, \stackrel{\alpha}{+}, \cdot)$ and
Vector Space $(\mathbb{R}^d, \stackrel{\alpha}{+}, \cdot)$ -/

section PositiveAlphaAlgebra

/-- Bijection $\varphi_\alpha : \mathbb{R} \simeq \mathbb{R}$ for $\alpha > 0$, with inverse
$\varphi_{1/\alpha}$. -/
noncomputable def powerIsoEquiv {α : ℝ} (hα : 0 < α) : ℝ ≃ ℝ where
  toFun := powerIso α
  invFun := powerIso (1 / α)
  left_inv := powerIso_inv_cancel hα
  right_inv := powerIso_cancel_inv hα

@[simp] lemma powerIsoEquiv_apply {α : ℝ} (hα : 0 < α) (lam : ℝ) :
    powerIsoEquiv hα lam = powerIso α lam := rfl

@[simp] lemma powerIsoEquiv_symm_apply {α : ℝ} (hα : 0 < α) (lam : ℝ) :
    (powerIsoEquiv hα).symm lam = powerIso (1 / α) lam := rfl

/-- Coordinatewise bijection $\phi_\alpha : \mathbb{R}^d \simeq \mathbb{R}^d$ for $\alpha > 0$. -/
noncomputable def phiMapEquiv {d : ℕ} {α : ℝ} (hα : 0 < α) : (Fin d → ℝ) ≃ (Fin d → ℝ) where
  toFun := phiMap α
  invFun := phiMap (1 / α)
  left_inv := phiMap_inv_cancel hα
  right_inv := phiMap_cancel_inv hα

@[simp] lemma phiMapEquiv_apply {d : ℕ} {α : ℝ} (hα : 0 < α) (x : Fin d → ℝ) :
    phiMapEquiv hα x = phiMap α x := rfl

@[simp] lemma phiMapEquiv_symm_apply {d : ℕ} {α : ℝ} (hα : 0 < α) (x : Fin d → ℝ) :
    (phiMapEquiv hα).symm x = phiMap (1 / α) x := rfl

/-- Carrier for the deformed scalar field $(\mathbb{R}, \stackrel{\alpha}{+}, \cdot)$ of §3.1. -/
@[ext]
structure PhiScalar (α : ℝ) where
  /-- Underlying real scalar. -/
  val : ℝ

/-- Equivalence between `PhiScalar α` and `ℝ` via $\varphi_\alpha$ for $\alpha > 0$. -/
noncomputable def phiScalarEquiv {α : ℝ} (hα : 0 < α) : PhiScalar α ≃ ℝ where
  toFun x := powerIso α x.val
  invFun y := ⟨powerIso (1 / α) y⟩
  left_inv x := by ext; exact powerIso_inv_cancel hα x.val
  right_inv y := powerIso_cancel_inv hα y

@[simp] lemma phiScalarEquiv_apply {α : ℝ} (hα : 0 < α) (x : PhiScalar α) :
    phiScalarEquiv hα x = powerIso α x.val := rfl

@[simp] lemma phiScalarEquiv_symm_apply {α : ℝ} (hα : 0 < α) (y : ℝ) :
    ((phiScalarEquiv hα).symm y).val = powerIso (1 / α) y := rfl

/-- Scalar field structure on $(\mathbb{R}, \stackrel{\alpha}{+}, \cdot)$ (`PhiScalar α`) for
$\alpha > 0$, transported from `Field ℝ` along $\varphi_\alpha$. -/
noncomputable abbrev fieldPhiScalar {α : ℝ} (hα : 0 < α) : Field (PhiScalar α) :=
  (phiScalarEquiv hα).field

lemma powerIso_neg_val {α : ℝ} (hα : α ≠ 0) (a : ℝ) : powerIso α (-a) = -powerIso α a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [powerIso_nonneg (neg_pos.mpr ha).le, powerIso_neg ha, neg_neg]
  · simp [powerIso_zero hα]
  · rw [powerIso_neg (neg_neg_of_pos ha), neg_neg, powerIso_nonneg ha.le]

lemma PhiScalar.add_val {α : ℝ} (hα : 0 < α) (a b : PhiScalar α) :
    let _ : Field (PhiScalar α) := fieldPhiScalar hα
    (a + b).val = phiScalarAdd α a.val b.val :=
  (phiScalarAdd_def α a.val b.val).symm

lemma PhiScalar.zero_val {α : ℝ} (hα : 0 < α) :
    let _ : Field (PhiScalar α) := fieldPhiScalar hα
    (0 : PhiScalar α).val = 0 :=
  powerIso_zero (one_div_pos.mpr hα).ne'

lemma PhiScalar.one_val {α : ℝ} (hα : 0 < α) :
    let _ : Field (PhiScalar α) := fieldPhiScalar hα
    (1 : PhiScalar α).val = 1 := by
  let _ : Field (PhiScalar α) := fieldPhiScalar hα
  exact powerIso_one (1 / α)

lemma PhiScalar.mul_val {α : ℝ} (hα : 0 < α) (a b : PhiScalar α) :
    let _ : Field (PhiScalar α) := fieldPhiScalar hα
    (a * b).val = a.val * b.val := by
  let _ : Field (PhiScalar α) := fieldPhiScalar hα
  change powerIso (1 / α) (powerIso α a.val * powerIso α b.val) = a.val * b.val
  rw [← powerIso_mul hα.ne', powerIso_inv_cancel hα]

lemma PhiScalar.neg_val {α : ℝ} (hα : 0 < α) (a : PhiScalar α) :
    let _ : Field (PhiScalar α) := fieldPhiScalar hα
    (-a).val = -a.val := by
  let _ : Field (PhiScalar α) := fieldPhiScalar hα
  change powerIso (1 / α) (-powerIso α a.val) = -a.val
  rw [← powerIso_neg_val hα.ne', powerIso_inv_cancel hα]

/-- Field isomorphism $(\mathbb{R}, \stackrel{\alpha}{+}, \cdot) \simeq_{+\ast} \mathbb{R}$ induced
by $\varphi_\alpha$ for $\alpha > 0$. -/
noncomputable def phiScalarRingEquiv {α : ℝ} (hα : 0 < α) :
    let _ : Field (PhiScalar α) := fieldPhiScalar hα
    PhiScalar α ≃+* ℝ := by
  let _ : Field (PhiScalar α) := fieldPhiScalar hα
  exact (phiScalarEquiv hα).ringEquiv

/-- Carrier for the deformed vector space $(\mathbb{R}^d, \stackrel{\alpha}{+}, \cdot)$ of §3.1. -/
@[ext]
structure PhiVec (α : ℝ) (d : ℕ) where
  /-- Underlying vector in $\mathbb{R}^d$. -/
  val : Fin d → ℝ

/-- Equivalence between `PhiVec α d` and `Fin d → ℝ` via $\phi_\alpha$ for $\alpha > 0$. -/
noncomputable def phiVecEquiv {d : ℕ} {α : ℝ} (hα : 0 < α) : PhiVec α d ≃ (Fin d → ℝ) where
  toFun x := phiMap α x.val
  invFun y := ⟨phiMap (1 / α) y⟩
  left_inv x := by ext i; exact congrFun (phiMap_inv_cancel hα x.val) i
  right_inv y := phiMap_cancel_inv hα y

/-- Additive commutative group structure on `PhiVec α d` for $\alpha > 0$. -/
noncomputable abbrev addCommGroupPhiVec {d : ℕ} {α : ℝ} (hα : 0 < α) :
    AddCommGroup (PhiVec α d) :=
  (phiVecEquiv hα).addCommGroup

lemma PhiVec.add_val {d : ℕ} {α : ℝ} (hα : 0 < α) (x y : PhiVec α d) :
    let _ : AddCommGroup (PhiVec α d) := addCommGroupPhiVec hα
    (x + y).val = phiAdd α x.val y.val :=
  (phiAdd_def α x.val y.val).symm

lemma PhiVec.zero_val {d : ℕ} {α : ℝ} (hα : 0 < α) :
    let _ : AddCommGroup (PhiVec α d) := addCommGroupPhiVec hα
    (0 : PhiVec α d).val = 0 := by
  let _ : AddCommGroup (PhiVec α d) := addCommGroupPhiVec hα
  ext i
  exact powerIso_zero (one_div_pos.mpr hα).ne'

/-- Additive isomorphism between `PhiVec α d` and `Fin d → ℝ` for $\alpha > 0$. -/
noncomputable def phiVecAddEquiv {d : ℕ} {α : ℝ} (hα : 0 < α) :
    let _ : AddCommGroup (PhiVec α d) := addCommGroupPhiVec hα
    PhiVec α d ≃+ (Fin d → ℝ) := by
  let _ : AddCommGroup (PhiVec α d) := addCommGroupPhiVec hα
  exact (phiVecEquiv hα).addEquiv

/-- Standard $\mathbb{R}$-action on $\mathbb{R}^d$ pulled back along `phiScalarRingEquiv` so that
`Fin d → ℝ` is a `PhiScalar α`-module via $c \bullet y = \varphi_\alpha(c) \cdot y$. -/
noncomputable abbrev phiTargetModule {α : ℝ} (hα : 0 < α) (d : ℕ) :
    let _ : Field (PhiScalar α) := fieldPhiScalar hα
    Module (PhiScalar α) (Fin d → ℝ) :=
  let _ : Field (PhiScalar α) := fieldPhiScalar hα
  Module.compHom (Fin d → ℝ) (phiScalarRingEquiv hα).toRingHom

/-- Vector-space (`Module`) structure of $(\mathbb{R}^d, \stackrel{\alpha}{+}, \cdot)$ over the
deformed scalar field $(\mathbb{R}, \stackrel{\alpha}{+}, \cdot)$ for $\alpha > 0$. -/
noncomputable abbrev modulePhiVec {d : ℕ} {α : ℝ} (hα : 0 < α) :
    let _ : Field (PhiScalar α) := fieldPhiScalar hα
    let _ : AddCommGroup (PhiVec α d) := addCommGroupPhiVec hα
    Module (PhiScalar α) (PhiVec α d) :=
  let _ : Field (PhiScalar α) := fieldPhiScalar hα
  let _ : AddCommGroup (PhiVec α d) := addCommGroupPhiVec hα
  let _ : Module (PhiScalar α) (Fin d → ℝ) := phiTargetModule hα d
  (phiVecAddEquiv (d := d) hα).module (PhiScalar α)

lemma PhiVec.smul_val {d : ℕ} {α : ℝ} (hα : 0 < α)
    (c : PhiScalar α) (x : PhiVec α d) :
    let _ : Field (PhiScalar α) := fieldPhiScalar hα
    let _ : AddCommGroup (PhiVec α d) := addCommGroupPhiVec hα
    let _ : Module (PhiScalar α) (PhiVec α d) := modulePhiVec hα
    (c • x).val = c.val • x.val := by
  let _ : Field (PhiScalar α) := fieldPhiScalar hα
  let _ : AddCommGroup (PhiVec α d) := addCommGroupPhiVec hα
  let _ : Module (PhiScalar α) (PhiVec α d) := modulePhiVec hα
  ext i
  change powerIso (1 / α) (powerIso α c.val * powerIso α (x.val i)) = c.val * x.val i
  rw [← powerIso_mul hα.ne', powerIso_inv_cancel hα]

/-- Linear isomorphism between $(\mathbb{R}^d, \stackrel{\alpha}{+}, \cdot)$ and $\mathbb{R}^d$
(with $\varphi_\alpha$-twisted scalar action) over `PhiScalar α`. -/
noncomputable def phiVecLinearEquiv {d : ℕ} {α : ℝ} (hα : 0 < α) :
    let _ : Field (PhiScalar α) := fieldPhiScalar hα
    let _ : AddCommGroup (PhiVec α d) := addCommGroupPhiVec hα
    let _ : Module (PhiScalar α) (PhiVec α d) := modulePhiVec hα
    let _ : Module (PhiScalar α) (Fin d → ℝ) := phiTargetModule hα d
    PhiVec α d ≃ₗ[PhiScalar α] (Fin d → ℝ) := by
  let _ : Field (PhiScalar α) := fieldPhiScalar hα
  let _ : AddCommGroup (PhiVec α d) := addCommGroupPhiVec hα
  let _ : Module (PhiScalar α) (PhiVec α d) := modulePhiVec hα
  let _ : Module (PhiScalar α) (Fin d → ℝ) := phiTargetModule hα d
  exact (phiVecAddEquiv (d := d) hα).linearEquiv (PhiScalar α)

end PositiveAlphaAlgebra

/-! ### Part 2: Negative-$\alpha$ Extended Domain $K = \{\infty\} \cup \mathbb{R} \setminus \{0\}$,
Field/Vector-Space Structures, and $\phi_\alpha = \phi_{-1} \circ \phi_{|\alpha|}$ -/

section NegativeAlphaAlgebra

/-- Extended scalar set $K = \{\infty\} \cup \mathbb{R} \setminus \{0\}$ of Section 3.1 for
negative-power isomorphisms $\alpha \in (-\infty, 0)$. -/
inductive SignedInvReal : Type
  | infty : SignedInvReal
  | nz (val : ℝ) (h : val ≠ 0) : SignedInvReal

/-- Signed negative-power map $\varphi_\alpha : K \to \mathbb{R}$ mapping $\infty \mapsto 0$,
$\lambda > 0 \mapsto \lambda^\alpha$, and $\lambda < 0 \mapsto -|\lambda|^\alpha$. -/
noncomputable def negPowerIso (α : ℝ) : SignedInvReal → ℝ
  | .infty => 0
  | .nz lam _ => powerIso α lam

@[simp] lemma negPowerIso_infty (α : ℝ) : negPowerIso α .infty = 0 := rfl

@[simp] lemma negPowerIso_nz (α lam : ℝ) (h : lam ≠ 0) :
    negPowerIso α (.nz lam h) = powerIso α lam := rfl

lemma powerIso_ne_zero_of_ne_zero (α : ℝ) {lam : ℝ} (h : lam ≠ 0) :
    powerIso α lam ≠ 0 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [powerIso_neg hlt]
    exact neg_ne_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr hlt) α).ne'
  · exact (powerIso_pos_of_pos hgt).ne'

lemma powerIso_inv_cancel_of_ne_zero {α : ℝ} (hα : α ≠ 0) {lam : ℝ} (hlam : lam ≠ 0) :
    powerIso (1 / α) (powerIso α lam) = lam := by
  rcases lt_or_gt_of_ne hlam with hlt | hgt
  · rw [powerIso_neg hlt,
      powerIso_neg (neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hlt) α)),
      neg_neg, ← Real.rpow_mul (neg_pos.mpr hlt).le, mul_one_div_cancel hα,
      Real.rpow_one, neg_neg]
  · rw [powerIso_nonneg hgt.le, powerIso_nonneg (Real.rpow_pos_of_pos hgt α).le,
      ← Real.rpow_mul hgt.le, mul_one_div_cancel hα, Real.rpow_one]

/-- Inverse map $\varphi_\alpha^{-1} : \mathbb{R} \to K$ sending $0 \mapsto \infty$ and
$y \neq 0 \mapsto \varphi_{1/\alpha}(y)$. -/
noncomputable def negPowerInvIso (α : ℝ) (y : ℝ) : SignedInvReal :=
  if hy : y = 0 then .infty else .nz (powerIso (1 / α) y) (powerIso_ne_zero_of_ne_zero (1 / α) hy)

@[simp] lemma negPowerInvIso_zero (α : ℝ) : negPowerInvIso α 0 = .infty := by
  simp [negPowerInvIso]

lemma negPowerInvIso_ne_zero (α : ℝ) {y : ℝ} (hy : y ≠ 0) :
    negPowerInvIso α y = .nz (powerIso (1 / α) y) (powerIso_ne_zero_of_ne_zero (1 / α) hy) := by
  simp [negPowerInvIso, hy]

/-- Bijection $\varphi_\alpha : K \simeq \mathbb{R}$ for $\alpha < 0$. -/
noncomputable def negPowerIsoEquiv {α : ℝ} (hα : α < 0) : SignedInvReal ≃ ℝ where
  toFun := negPowerIso α
  invFun := negPowerInvIso α
  left_inv z := by
    cases z with
    | infty => simp
    | nz lam hlam =>
      have hp : powerIso α lam ≠ 0 := powerIso_ne_zero_of_ne_zero α hlam
      simp only [negPowerIso_nz, negPowerInvIso_ne_zero α hp]
      congr 1
      exact powerIso_inv_cancel_of_ne_zero hα.ne hlam
  right_inv y := by
    by_cases hy : y = 0
    · subst hy; simp
    · simp only [negPowerInvIso_ne_zero α hy, negPowerIso_nz]
      have h1 : 1 / α ≠ 0 := one_div_ne_zero hα.ne
      simpa [one_div_one_div] using powerIso_inv_cancel_of_ne_zero h1 hy

/-- Coordinatewise bijection $\phi_\alpha : K^d \to \mathbb{R}^d$. -/
noncomputable def negPhiMap {d : ℕ} (α : ℝ) (x : Fin d → SignedInvReal) : Fin d → ℝ :=
  fun i ↦ negPowerIso α (x i)

@[simp] lemma negPhiMap_apply {d : ℕ} (α : ℝ) (x : Fin d → SignedInvReal) (i : Fin d) :
    negPhiMap α x i = negPowerIso α (x i) := rfl

/-- Coordinatewise equivalence $\phi_\alpha : K^d \simeq \mathbb{R}^d$ for $\alpha < 0$. -/
noncomputable def negPhiMapEquiv {d : ℕ} {α : ℝ} (hα : α < 0) :
    (Fin d → SignedInvReal) ≃ (Fin d → ℝ) :=
  Equiv.piCongrRight fun _ ↦ negPowerIsoEquiv hα

@[simp] lemma negPhiMapEquiv_apply {d : ℕ} {α : ℝ} (hα : α < 0) (x : Fin d → SignedInvReal) :
    negPhiMapEquiv hα x = negPhiMap α x := rfl

/-- Scalar $\alpha$-addition $\lambda \stackrel{\alpha}{+} \mu =
\varphi_\alpha^{-1}(\varphi_\alpha(\lambda) + \varphi_\alpha(\mu))$ on $K$. -/
noncomputable def negPhiScalarAdd (α : ℝ) (a b : SignedInvReal) : SignedInvReal :=
  negPowerInvIso α (negPowerIso α a + negPowerIso α b)

/-- Scalar $\alpha$-multiplication $\lambda \stackrel{\alpha}{\cdot} \mu =
\varphi_\alpha^{-1}(\varphi_\alpha(\lambda) \cdot \varphi_\alpha(\mu))$ on $K$. -/
noncomputable def negPhiScalarMul (α : ℝ) (a b : SignedInvReal) : SignedInvReal :=
  negPowerInvIso α (negPowerIso α a * negPowerIso α b)

/-- Vector $\alpha$-addition $x \stackrel{\alpha}{+} y = \phi_\alpha^{-1}(\phi_\alpha(x) +
\phi_\alpha(y))$ on $K^d$. -/
noncomputable def negPhiAdd {d : ℕ} (α : ℝ) (x y : Fin d → SignedInvReal) :
    Fin d → SignedInvReal :=
  fun i ↦ negPhiScalarAdd α (x i) (y i)

/-- Scalar-vector $\alpha$-multiplication $\lambda \stackrel{\alpha}{\cdot} x =
\phi_\alpha^{-1}(\varphi_\alpha(\lambda) \cdot \phi_\alpha(x))$ on $K^d$. -/
noncomputable def negPhiSmul {d : ℕ} (α : ℝ) (lam : SignedInvReal)
    (x : Fin d → SignedInvReal) : Fin d → SignedInvReal :=
  fun i ↦ negPhiScalarMul α lam (x i)

/-- Carrier for the negative-$\alpha$ scalar field
$(K, \stackrel{\alpha}{+}, \stackrel{\alpha}{\cdot})$ of Section 3.1. -/
@[ext]
structure NegPhiScalar (α : ℝ) where
  /-- Underlying element in $K = \{\infty\} \cup \mathbb{R} \setminus \{0\}$. -/
  val : SignedInvReal

/-- Equivalence between `NegPhiScalar α` and `ℝ` via $\varphi_\alpha$ for $\alpha < 0$. -/
noncomputable def negPhiScalarEquiv {α : ℝ} (hα : α < 0) : NegPhiScalar α ≃ ℝ where
  toFun x := negPowerIsoEquiv hα x.val
  invFun y := ⟨(negPowerIsoEquiv hα).symm y⟩
  left_inv x := by ext; exact (negPowerIsoEquiv hα).left_inv x.val
  right_inv y := (negPowerIsoEquiv hα).right_inv y

/-- Scalar field structure on $(K, \stackrel{\alpha}{+}, \stackrel{\alpha}{\cdot})$ for
$\alpha < 0$. -/
noncomputable abbrev fieldNegPhiScalar {α : ℝ} (hα : α < 0) : Field (NegPhiScalar α) :=
  (negPhiScalarEquiv hα).field

lemma NegPhiScalar.add_val {α : ℝ} (hα : α < 0) (a b : NegPhiScalar α) :
    let _ : Field (NegPhiScalar α) := fieldNegPhiScalar hα
    (a + b).val = negPhiScalarAdd α a.val b.val := rfl

lemma NegPhiScalar.mul_val {α : ℝ} (hα : α < 0) (a b : NegPhiScalar α) :
    let _ : Field (NegPhiScalar α) := fieldNegPhiScalar hα
    (a * b).val = negPhiScalarMul α a.val b.val := rfl

lemma NegPhiScalar.zero_val {α : ℝ} (hα : α < 0) :
    let _ : Field (NegPhiScalar α) := fieldNegPhiScalar hα
    (0 : NegPhiScalar α).val = .infty := by
  let _ : Field (NegPhiScalar α) := fieldNegPhiScalar hα
  change negPowerInvIso α 0 = .infty
  exact negPowerInvIso_zero α

/-- Field isomorphism
$(K, \stackrel{\alpha}{+}, \stackrel{\alpha}{\cdot}) \simeq_{+\ast} \mathbb{R}$ for $\alpha < 0$. -/
noncomputable def negPhiScalarRingEquiv {α : ℝ} (hα : α < 0) :
    let _ : Field (NegPhiScalar α) := fieldNegPhiScalar hα
    NegPhiScalar α ≃+* ℝ := by
  let _ : Field (NegPhiScalar α) := fieldNegPhiScalar hα
  exact (negPhiScalarEquiv hα).ringEquiv

/-- Carrier for the negative-$\alpha$ vector space $(K^d, \stackrel{\alpha}{+},
\stackrel{\alpha}{\cdot})$ of Section 3.1. -/
@[ext]
structure NegPhiVec (α : ℝ) (d : ℕ) where
  /-- Underlying vector in $K^d$. -/
  val : Fin d → SignedInvReal

/-- Equivalence between `NegPhiVec α d` and `Fin d → ℝ` via $\phi_\alpha$ for $\alpha < 0$. -/
noncomputable def negPhiVecEquiv {d : ℕ} {α : ℝ} (hα : α < 0) :
    NegPhiVec α d ≃ (Fin d → ℝ) where
  toFun x := negPhiMapEquiv hα x.val
  invFun y := ⟨(negPhiMapEquiv hα).symm y⟩
  left_inv x := by ext i; exact congrFun ((negPhiMapEquiv hα).left_inv x.val) i
  right_inv y := (negPhiMapEquiv hα).right_inv y

/-- Additive commutative group structure on `NegPhiVec α d` for $\alpha < 0$. -/
noncomputable abbrev addCommGroupNegPhiVec {d : ℕ} {α : ℝ} (hα : α < 0) :
    AddCommGroup (NegPhiVec α d) :=
  (negPhiVecEquiv hα).addCommGroup

lemma NegPhiVec.add_val {d : ℕ} {α : ℝ} (hα : α < 0) (x y : NegPhiVec α d) :
    let _ : AddCommGroup (NegPhiVec α d) := addCommGroupNegPhiVec hα
    (x + y).val = negPhiAdd α x.val y.val := rfl

/-- Additive isomorphism between `NegPhiVec α d` and `Fin d → ℝ` for $\alpha < 0$. -/
noncomputable def negPhiVecAddEquiv {d : ℕ} {α : ℝ} (hα : α < 0) :
    let _ : AddCommGroup (NegPhiVec α d) := addCommGroupNegPhiVec hα
    NegPhiVec α d ≃+ (Fin d → ℝ) := by
  let _ : AddCommGroup (NegPhiVec α d) := addCommGroupNegPhiVec hα
  exact (negPhiVecEquiv hα).addEquiv

/-- Target module action of `NegPhiScalar α` on `Fin d → ℝ` via `negPhiScalarRingEquiv`. -/
noncomputable abbrev negPhiTargetModule {α : ℝ} (hα : α < 0) (d : ℕ) :
    let _ : Field (NegPhiScalar α) := fieldNegPhiScalar hα
    Module (NegPhiScalar α) (Fin d → ℝ) :=
  let _ : Field (NegPhiScalar α) := fieldNegPhiScalar hα
  Module.compHom (Fin d → ℝ) (negPhiScalarRingEquiv hα).toRingHom

/-- Vector-space (`Module`) structure of $(K^d, \stackrel{\alpha}{+}, \stackrel{\alpha}{\cdot})$
over $(K, \stackrel{\alpha}{+}, \stackrel{\alpha}{\cdot})$ for $\alpha < 0$. -/
noncomputable abbrev moduleNegPhiVec {d : ℕ} {α : ℝ} (hα : α < 0) :
    let _ : Field (NegPhiScalar α) := fieldNegPhiScalar hα
    let _ : AddCommGroup (NegPhiVec α d) := addCommGroupNegPhiVec hα
    Module (NegPhiScalar α) (NegPhiVec α d) :=
  let _ : Field (NegPhiScalar α) := fieldNegPhiScalar hα
  let _ : AddCommGroup (NegPhiVec α d) := addCommGroupNegPhiVec hα
  let _ : Module (NegPhiScalar α) (Fin d → ℝ) := negPhiTargetModule hα d
  (negPhiVecAddEquiv (d := d) hα).module (NegPhiScalar α)

lemma NegPhiVec.smul_val {d : ℕ} {α : ℝ} (hα : α < 0)
    (c : NegPhiScalar α) (x : NegPhiVec α d) :
    let _ : Field (NegPhiScalar α) := fieldNegPhiScalar hα
    let _ : AddCommGroup (NegPhiVec α d) := addCommGroupNegPhiVec hα
    let _ : Module (NegPhiScalar α) (NegPhiVec α d) := moduleNegPhiVec hα
    (c • x).val = negPhiSmul α c.val x.val := rfl

/-- Linear isomorphism between $(K^d, \stackrel{\alpha}{+}, \stackrel{\alpha}{\cdot})$ and
$\mathbb{R}^d$ over `NegPhiScalar α`. -/
noncomputable def negPhiVecLinearEquiv {d : ℕ} {α : ℝ} (hα : α < 0) :
    let _ : Field (NegPhiScalar α) := fieldNegPhiScalar hα
    let _ : AddCommGroup (NegPhiVec α d) := addCommGroupNegPhiVec hα
    let _ : Module (NegPhiScalar α) (NegPhiVec α d) := moduleNegPhiVec hα
    let _ : Module (NegPhiScalar α) (Fin d → ℝ) := negPhiTargetModule hα d
    NegPhiVec α d ≃ₗ[NegPhiScalar α] (Fin d → ℝ) := by
  let _ : Field (NegPhiScalar α) := fieldNegPhiScalar hα
  let _ : AddCommGroup (NegPhiVec α d) := addCommGroupNegPhiVec hα
  let _ : Module (NegPhiScalar α) (NegPhiVec α d) := moduleNegPhiVec hα
  let _ : Module (NegPhiScalar α) (Fin d → ℝ) := negPhiTargetModule hα d
  exact (negPhiVecAddEquiv (d := d) hα).linearEquiv (NegPhiScalar α)

/-- Positive-power endomorphism on $K = \{\infty\} \cup \mathbb{R} \setminus \{0\}$ preserving
$\infty$ and applying $\varphi_\beta$ to $\mathbb{R} \setminus \{0\}$. -/
noncomputable def posPowerSigned (β : ℝ) : SignedInvReal → SignedInvReal
  | .infty => .infty
  | .nz lam h => .nz (powerIso β lam) (powerIso_ne_zero_of_ne_zero β h)

/-- Coordinatewise positive-power map $\phi_\beta : K^d \to K^d$. -/
noncomputable def posPhiSigned {d : ℕ} (β : ℝ) (x : Fin d → SignedInvReal) :
    Fin d → SignedInvReal :=
  fun i ↦ posPowerSigned β (x i)

/-- Scalar composition identity
$\varphi_\alpha(\lambda) = \varphi_{-1}(\varphi_{|\alpha|}(\lambda))$ for $\alpha < 0$ and
$\lambda \neq 0$. -/
theorem powerIso_neg_eq_comp_abs {α : ℝ} (hα : α < 0) {lam : ℝ} (hlam : lam ≠ 0) :
    powerIso α lam = powerIso (-1) (powerIso |α| lam) := by
  have habs : |α| = -α := abs_of_neg hα
  rcases lt_or_gt_of_ne hlam with hlt | hgt
  · have hpos : 0 < (-lam) ^ (-α) := Real.rpow_pos_of_pos (neg_pos.mpr hlt) (-α)
    rw [habs, powerIso_neg hlt, powerIso_neg hlt, powerIso_neg (neg_neg_of_pos hpos),
      neg_neg, ← Real.rpow_mul (neg_pos.mpr hlt).le, neg_mul_neg, mul_one]
  · have hpos : 0 < lam ^ (-α) := Real.rpow_pos_of_pos hgt (-α)
    rw [habs, powerIso_nonneg hgt.le, powerIso_nonneg hgt.le, powerIso_nonneg hpos.le,
      ← Real.rpow_mul hgt.le, neg_mul_neg, mul_one]

/-- Vector composition identity $\phi_\alpha(x) = \phi_{-1}(\phi_{|\alpha|}(x))$ for $\alpha < 0$
and $x \in (\mathbb{R} \setminus \{0\})^d$ (§3.1). -/
theorem phiMap_neg_eq_comp_abs {d : ℕ} {α : ℝ} (hα : α < 0) {x : Fin d → ℝ}
    (hx : ∀ i, x i ≠ 0) :
    phiMap α x = phiMap (-1) (phiMap |α| x) := by
  ext i
  exact powerIso_neg_eq_comp_abs hα (hx i)

/-- Extended scalar composition identity $\varphi_\alpha = \varphi_{-1} \circ \varphi_{|\alpha|}$
on all of $K = \{\infty\} \cup \mathbb{R} \setminus \{0\}$ for $\alpha < 0$. -/
theorem negPowerIso_eq_neg_one_comp_abs {α : ℝ} (hα : α < 0) (z : SignedInvReal) :
    negPowerIso α z = negPowerIso (-1) (posPowerSigned |α| z) := by
  cases z with
  | infty => rfl
  | nz lam hlam => exact powerIso_neg_eq_comp_abs hα hlam

/-- Extended vector composition identity $\phi_\alpha = \phi_{-1} \circ \phi_{|\alpha|}$ on all of
$K^d$ for $\alpha < 0$ (§3.1). -/
theorem negPhiMap_eq_neg_one_comp_abs {d : ℕ} {α : ℝ} (hα : α < 0)
    (x : Fin d → SignedInvReal) :
    negPhiMap α x = negPhiMap (-1) (posPhiSigned |α| x) := by
  ext i
  exact negPowerIso_eq_neg_one_comp_abs hα (x i)

end NegativeAlphaAlgebra

/-! ### Part 3: Section 3.3 $\ell$-ary Kolm–Pollack Dequantization Limits -/

section DequantizationSumLimits

private lemma kpSumBot_eq_bot_of_forall_bot {l : ℕ} (α : ℝ) {f : Fin l → WithBot ℝ}
    (hf : ∀ k, f k = ⊥) :
    kpSumBot α f = ⊥ := by
  rw [kpSumBot_def]
  have h0 : ∑ k, expBotAlpha α (f k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hf k, expBotAlpha_bot]
  simp [h0]

private lemma kpSumTop_eq_top_of_forall_top {l : ℕ} (α : ℝ) {f : Fin l → WithTop ℝ}
    (hf : ∀ k, f k = ⊤) :
    kpSumTop α f = ⊤ := by
  rw [kpSumTop_def]
  have h0 : ∑ k, expTopAlpha α (f k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hf k, expTopAlpha_top]
  simp [h0]

/-- Real-valued $\ell$-ary Kolm–Pollack dequantization limit as $\alpha \to +\infty$ when at least
one summand in $\mathbb{M}_\infty = \mathbb{R} \cup \{-\infty\}$ is finite. -/
theorem tendsto_kpSumBot_real_atTop {l : ℕ} {f : Fin l → WithBot ℝ} (hf : ∃ k, f k ≠ ⊥) :
    ∃ M : ℝ, (M : WithBot ℝ) = ⨆ k, f k ∧
      Tendsto (fun α : ℝ ↦ (1 / α) * Real.log (∑ k, expBotAlpha α (f k))) atTop (𝓝 M) := by
  classical
  obtain ⟨k₀, hk₀⟩ := hf
  have hne : Nonempty (Fin l) := ⟨k₀⟩
  have hbdd : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  obtain ⟨k_max, hk_max⟩ := exists_eq_ciSup_of_finite (f := f)
  have hsup_ne_bot : (⨆ k, f k) ≠ ⊥ := by
    intro hbot
    exact hk₀ (le_bot_iff.mp ((le_ciSup hbdd k₀).trans_eq hbot))
  have hfk_ne_bot : f k_max ≠ ⊥ := hk_max.symm ▸ hsup_ne_bot
  cases hfk_max : f k_max using WithBot.recBotCoe with
  | bot => exact absurd hfk_max hfk_ne_bot
  | coe M =>
    have hM_sup : (M : WithBot ℝ) = ⨆ k, f k := hfk_max.symm.trans hk_max
    refine ⟨M, hM_sup, ?_⟩
    have h_squeeze : ∀ᶠ α : ℝ in atTop,
        M ≤ (1 / α) * Real.log (∑ k, expBotAlpha α (f k)) ∧
          (1 / α) * Real.log (∑ k, expBotAlpha α (f k)) ≤ M + Real.log l / α := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
      have hsingle : Real.exp (α * M) ≤ ∑ k, expBotAlpha α (f k) := by
        have h1 : expBotAlpha α (f k_max) = Real.exp (α * M) := by rw [hfk_max, expBotAlpha_coe]
        rw [← h1]
        exact Finset.single_le_sum (fun k _ ↦ expBotAlpha_nonneg α (f k)) (Finset.mem_univ k_max)
      have hupper : ∑ k, expBotAlpha α (f k) ≤ (l : ℝ) * Real.exp (α * M) := by
        calc ∑ k, expBotAlpha α (f k)
            ≤ ∑ _k : Fin l, Real.exp (α * M) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hle_k : f k ≤ (M : WithBot ℝ) := (le_ciSup hbdd k).trans_eq hM_sup.symm
              cases hfk : f k using WithBot.recBotCoe with
              | bot => simp [(Real.exp_pos _).le]
              | coe r =>
                rw [hfk] at hle_k
                have hr : r ≤ M := WithBot.coe_le_coe.mp hle_k
                simpa using Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr hα.le)
          _ = (l : ℝ) * Real.exp (α * M) := by simp
      have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr k₀.pos
      have hlow : M ≤ (1 / α) * Real.log (∑ k, expBotAlpha α (f k)) := by
        have hlog := Real.log_le_log (Real.exp_pos _) hsingle
        rw [Real.log_exp] at hlog
        rw [one_div_mul_eq_div, le_div_iff₀ hα]
        linarith
      have hhigh : (1 / α) * Real.log (∑ k, expBotAlpha α (f k)) ≤ M + Real.log l / α := by
        have hlog := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hsingle) hupper
        rw [Real.log_mul hl_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
        rw [one_div_mul_eq_div, div_le_iff₀ hα]
        have hmul : (M + Real.log l / α) * α = Real.log l + α * M := by field_simp [hα.ne']; ring
        linarith
      exact ⟨hlow, hhigh⟩
    have h_top_lim : Tendsto (fun α : ℝ ↦ M + Real.log l / α) atTop (𝓝 (M + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h_top_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_top_lim
      (h_squeeze.mono fun _ h ↦ h.1) (h_squeeze.mono fun _ h ↦ h.2)

/-- Topological $\ell$-ary Kolm–Pollack dequantization limit in $\mathbb{M}_\infty =
\mathbb{R} \cup \{-\infty\}$ (`WithBot ℝ`):
$\lim_{\alpha \to +\infty} \bigoplus_{k \in [\ell]}^\alpha f_k = \bigvee_{k \in [\ell]} f_k$. -/
theorem tendsto_kpSumBot_atTop {l : ℕ} (f : Fin l → WithBot ℝ) :
    Tendsto (fun α ↦ kpSumBot α f) atTop (𝓝 (⨆ k, f k)) := by
  by_cases hf : ∃ k, f k ≠ ⊥
  · obtain ⟨M, hM, hlim⟩ := tendsto_kpSumBot_real_atTop hf
    rw [← hM]
    have hcoe : Tendsto (fun α : ℝ ↦ (((1 / α) * Real.log (∑ k, expBotAlpha α (f k)) : ℝ) :
        WithBot ℝ)) atTop (𝓝 (M : WithBot ℝ)) :=
      (WithBot.continuous_coe.tendsto M).comp hlim
    refine hcoe.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α _
    obtain ⟨k₀, hk₀⟩ := hf
    have hspos : 0 < ∑ k, expBotAlpha α (f k) := by
      cases hfk : f k₀ using WithBot.recBotCoe with
      | bot => exact absurd hfk hk₀
      | coe r =>
        exact lt_of_lt_of_le (by simp [hfk, Real.exp_pos])
          (Finset.single_le_sum (fun k _ ↦ expBotAlpha_nonneg α (f k)) (Finset.mem_univ k₀))
    rw [kpSumBot_def]
    simp [hspos.ne']
  · push Not at hf
    have hsup : (⨆ k, f k) = ⊥ := by simp [hf]
    rw [hsup]
    exact tendsto_const_nhds.congr fun α ↦ (kpSumBot_eq_bot_of_forall_bot α hf).symm

/-- Coordinatewise Section 3.3 Max-Plus dequantization limit on $\mathbb{M}_\infty^d$:
$\lim_{\alpha \to +\infty} \bigoplus_{k \in [\ell]}^\alpha (t_k \otimes x_k)_i =
\bigvee_{k \in [\ell]} (t_k + x_{k,i})$. -/
theorem tendsto_kpSumBot_shift_atTop {l d : ℕ} (t : Fin l → WithBot ℝ)
    (A : Fin l → Fin d → WithBot ℝ) (i : Fin d) :
    Tendsto (fun α ↦ kpSumBot α (fun k ↦ t k + A k i)) atTop (𝓝 (⨆ k, (t k + A k i))) :=
  tendsto_kpSumBot_atTop fun k ↦ t k + A k i

/-- Topological $\ell$-ary Kolm–Pollack dequantization limit in $\mathbb{M}_{-\infty} =
\mathbb{R} \cup \{+\infty\}$ (`WithTop ℝ`):
$\lim_{\alpha \to -\infty} \bigoplus_{k \in [\ell]}^\alpha f_k = \bigwedge_{k \in [\ell]} f_k$. -/
theorem tendsto_kpSumTop_atBot {l : ℕ} (f : Fin l → WithTop ℝ) :
    Tendsto (fun α ↦ kpSumTop α f) atBot (𝓝 (⨅ k, f k)) := by
  by_cases hf : ∃ k, f k ≠ ⊤
  · let g : Fin l → WithBot ℝ := fun k ↦
      match f k with
      | ⊤ => ⊥
      | (r : ℝ) => ((-r : ℝ) : WithBot ℝ)
    obtain ⟨k₀, hk₀⟩ := hf
    have hne : Nonempty (Fin l) := ⟨k₀⟩
    have hg : ∃ k, g k ≠ ⊥ := by
      refine ⟨k₀, ?_⟩
      cases hfk : f k₀ using WithTop.recTopCoe with
      | top => exact absurd hfk hk₀
      | coe r => simp [g, hfk]
    obtain ⟨M, hM, hlim⟩ := tendsto_kpSumBot_real_atTop hg
    have hbdd_g : BddAbove (Set.range g) := (Set.finite_range g).bddAbove
    have hbdd_f : BddBelow (Set.range f) := (Set.finite_range f).bddBelow
    have hinf_eq : ((-M : ℝ) : WithTop ℝ) = ⨅ k, f k := by
      apply le_antisymm
      · refine le_ciInf fun k ↦ ?_
        cases hfk : f k using WithTop.recTopCoe with
        | top => exact le_top
        | coe r =>
          have hgk : g k = ((-r : ℝ) : WithBot ℝ) := by simp [g, hfk]
          have hle : ((-r : ℝ) : WithBot ℝ) ≤ (M : WithBot ℝ) := by
            have h1 : g k ≤ (M : WithBot ℝ) := (le_ciSup hbdd_g k).trans_eq hM.symm
            rwa [hgk] at h1
          exact WithTop.coe_le_coe.mpr (by linarith [WithBot.coe_le_coe.mp hle])
      · obtain ⟨k_max, hk_max⟩ := exists_eq_ciSup_of_finite (f := g)
        have hgk_max : g k_max = (M : WithBot ℝ) := hk_max.trans hM.symm
        cases hfk : f k_max using WithTop.recTopCoe with
        | top => simp [g, hfk] at hgk_max
        | coe r =>
          simp only [g, hfk, WithBot.coe_eq_coe] at hgk_max
          have hr : (-M : ℝ) = r := by linarith
          rw [hr]
          exact (ciInf_le hbdd_f k_max).trans_eq hfk
    rw [← hinf_eq]
    have hsum_eq : ∀ α : ℝ, ∑ k, expTopAlpha α (f k) = ∑ k, expBotAlpha (-α) (g k) := fun α ↦ by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      cases hfk : f k using WithTop.recTopCoe with
      | top => simp [g, hfk]
      | coe r => simp [g, hfk]
    have hreal : Tendsto (fun α : ℝ ↦ (1 / α) * Real.log (∑ k, expTopAlpha α (f k)))
        atBot (𝓝 (-M)) := by
      have hcomp := (hlim.comp tendsto_neg_atBot_atTop).neg
      refine hcomp.congr fun α ↦ ?_
      dsimp only [Function.comp_apply]
      rw [hsum_eq α]
      ring
    have hcoe : Tendsto (fun α : ℝ ↦ (((1 / α) * Real.log (∑ k, expTopAlpha α (f k)) : ℝ) :
        WithTop ℝ)) atBot (𝓝 ((-M : ℝ) : WithTop ℝ)) :=
      (WithTop.continuous_coe.tendsto (-M)).comp hreal
    refine hcoe.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with α _
    have hspos : 0 < ∑ k, expTopAlpha α (f k) := by
      cases hfk : f k₀ using WithTop.recTopCoe with
      | top => exact absurd hfk hk₀
      | coe r =>
        exact lt_of_lt_of_le (by simp [hfk, Real.exp_pos])
          (Finset.single_le_sum (fun k _ ↦ expTopAlpha_nonneg α (f k)) (Finset.mem_univ k₀))
    rw [kpSumTop_def]
    simp [hspos.ne']
  · push Not at hf
    have hinf : (⨅ k, f k) = ⊤ := by
      rcases isEmpty_or_nonempty (Fin l) with _ | _
      · simp
      · exact top_le_iff.mp (le_ciInf fun k ↦ (hf k).ge)
    rw [hinf]
    exact tendsto_const_nhds.congr fun α ↦ (kpSumTop_eq_top_of_forall_top α hf).symm

/-- Coordinatewise Section 3.3 Min-Plus dequantization limit on $\mathbb{M}_{-\infty}^d$:
$\lim_{\alpha \to -\infty} \bigoplus_{k \in [\ell]}^\alpha (t_k \otimes x_k)_i =
\bigwedge_{k \in [\ell]} (t_k + x_{k,i})$. -/
theorem tendsto_kpSumTop_shift_atBot {l d : ℕ} (t : Fin l → WithTop ℝ)
    (A : Fin l → Fin d → WithTop ℝ) (i : Fin d) :
    Tendsto (fun α ↦ kpSumTop α (fun k ↦ t k + A k i)) atBot (𝓝 (⨅ k, (t k + A k i))) :=
  tendsto_kpSumTop_atBot fun k ↦ t k + A k i

end DequantizationSumLimits

end Papers.arxiv_2408_08130
