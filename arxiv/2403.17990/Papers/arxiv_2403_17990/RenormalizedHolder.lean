module

/- Source paper attribution (adapted work):
   Adapted from: Yi C. Huang and Sijie Luo,
   "On noncommutative Hölder inequality of Sukochev and Zanin for weak Schatten class",
   arXiv:2403.17990, https://arxiv.org/abs/2403.17990.
   Copyright (c) 2024 Yi C. Huang and Sijie Luo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2403_17990.SingularValueStep

/-!
# Renormalized Weak Schatten Quantity and Noncommutative Hölder Inequality (`arXiv:2403.17990`)

Formalization of the Sukochev–Zanin constant identity, the renormalized weak Schatten quasi-norm,
the renormalized noncommutative Hölder inequality, and Theorem 1.3 (Sukochev–Zanin inequality)
from Yi C. Huang and Sijie Luo, *On noncommutative Hölder inequality of Sukochev and Zanin for
weak Schatten class* (`HuaY-LuoSJ-HolderSchatten.ltx`, lines
361–393).

## Main declarations

- **Sukochev–Zanin constant**: `ContinuousLinearMap.sukochevZaninConst`,
  `ContinuousLinearMap.sukochevZaninConst_def`, `ContinuousLinearMap.sukochevZaninConst_eq`,
  `ContinuousLinearMap.one_lt_sukochevZaninConst`, `ContinuousLinearMap.sukochevZaninConst_pos`.
- **Renormalized weak Schatten quantity (`\eqref{eqn:renorm}`)**:
  `ContinuousLinearMap.renormWeakSchattenENorm`, `ContinuousLinearMap.renormWeakSchattenNorm`,
  `ContinuousLinearMap.renormWeakSchattenENorm_def`,
  `ContinuousLinearMap.renormWeakSchattenNorm_def`,
  `ContinuousLinearMap.renormWeakSchattenENorm_of_nonpos`,
  `ContinuousLinearMap.renormWeakSchattenNorm_of_nonpos`,
  `ContinuousLinearMap.renormWeakSchattenENorm_of_pos`,
  `ContinuousLinearMap.renormWeakSchattenNorm_nonneg`,
  `ContinuousLinearMap.renormWeakSchattenENorm_eq_iSup_div`,
  `ContinuousLinearMap.renormWeakSchattenENorm_eq_rpow_mul_weakSchattenENorm`,
  `ContinuousLinearMap.renormWeakSchattenNorm_eq_rpow_mul_weakSchattenNorm`,
  `ContinuousLinearMap.memWeakSchatten_iff_renormWeakSchattenENorm_ne_top`,
  `ContinuousLinearMap.bddAbove_renormWeakSchatten_of_memWeakSchatten`,
  `ContinuousLinearMap.renormWeakSchattenNorm_eq_sSup`,
  `ContinuousLinearMap.renormWeakSchattenNorm_eq_sSup_div`,
  `ContinuousLinearMap.renormWeakSchattenENorm_zero`,
  `ContinuousLinearMap.renormWeakSchattenNorm_zero`,
  `ContinuousLinearMap.renormWeakSchattenENorm_smul`,
  `ContinuousLinearMap.renormWeakSchattenNorm_smul`,
  `ContinuousLinearMap.renormWeakSchattenENorm_neg`,
  `ContinuousLinearMap.renormWeakSchattenNorm_neg`,
  `ContinuousLinearMap.renormWeakSchattenENorm_adjoint`,
  `ContinuousLinearMap.renormWeakSchattenNorm_adjoint`,
  `ContinuousLinearMap.renormWeakSchattenENorm_modulus`,
  `ContinuousLinearMap.renormWeakSchattenNorm_modulus`.
- **Pointwise Section 2 bound**: `ContinuousLinearMap.rpow_mul_singularValueStep_div_comp_le`.
- **Renormalized Hölder inequality (`\label{thm:FZ}`)**:
  `ContinuousLinearMap.renormWeakSchattenENorm_comp_le`,
  `ContinuousLinearMap.MemWeakSchatten.comp_of_inv_add`,
  `ContinuousLinearMap.renormWeakSchattenNorm_comp_le`.
- **Sukochev–Zanin weak Schatten Hölder inequality**:
  `ContinuousLinearMap.sukochevZanin_weakSchattenENorm_comp_le`,
  `ContinuousLinearMap.sukochevZanin_weakSchattenNorm_comp_le`.

## Source correspondence

`HuaY-LuoSJ-HolderSchatten.ltx` (lines 361–393):
- Lines 361–365 (Theorem 1.3, Sukochev–Zanin inequality):
  `sukochevZaninConst`, `sukochevZanin_weakSchattenENorm_comp_le`,
  `sukochevZanin_weakSchattenNorm_comp_le`.
- Line 371 (constant identity $(p+q)^{1/p+1/q}/(q^{1/p}p^{1/q}) = p^{1/p}q^{1/q}/r^{1/r}$):
  `sukochevZaninConst_eq`, `one_lt_sukochevZaninConst`, `sukochevZaninConst_pos`.
- Lines 373–375 (`\label{eqn:renorm}`): `renormWeakSchattenENorm`, `renormWeakSchattenNorm`,
  `renormWeakSchattenENorm_eq_iSup_div`,
  `renormWeakSchattenENorm_eq_rpow_mul_weakSchattenENorm`,
  `renormWeakSchattenNorm_eq_rpow_mul_weakSchattenNorm`,
  `renormWeakSchattenNorm_eq_sSup`, `renormWeakSchattenNorm_eq_sSup_div`, and basic properties.
- Lines 378–382 (`\label{thm:FZ}`): `renormWeakSchattenENorm_comp_le`,
  `MemWeakSchatten.comp_of_inv_add`, `renormWeakSchattenNorm_comp_le`.
- Lines 389–392 (Section 2 pointwise inequality and supremum):
  `rpow_mul_singularValueStep_div_comp_le`.
-/

public section
noncomputable section

open Filter Set
open scoped ENNReal InnerProduct

namespace Papers.arxiv_2403_17990

open _root_.ContinuousLinearMap

namespace ContinuousLinearMap

/-! ### Sukochev–Zanin constant and algebraic identity -/

section SukochevZaninConst

/-- Optimal constant `(p + q) ^ (1 / p + 1 / q) / (q ^ (1 / p) * p ^ (1 / q))` appearing in
the Sukochev–Zanin weak Schatten Hölder inequality. -/
def sukochevZaninConst (p q : ℝ) : ℝ :=
  (p + q) ^ (1 / p + 1 / q) / (q ^ (1 / p) * p ^ (1 / q))

/-- Definitional unfolding of `sukochevZaninConst`. -/
theorem sukochevZaninConst_def (p q : ℝ) :
    sukochevZaninConst p q = (p + q) ^ (1 / p + 1 / q) / (q ^ (1 / p) * p ^ (1 / q)) := by
  rw [sukochevZaninConst]

/-- Algebraic rewriting of `sukochevZaninConst p q` as `p ^ (1 / p) * q ^ (1 / q) / r ^ (1 / r)`
whenever `0 < p`, `0 < q`, `0 < r`, and `1 / r = 1 / p + 1 / q`. -/
theorem sukochevZaninConst_eq {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hinv : 1 / r = 1 / p + 1 / q) :
    sukochevZaninConst p q = p ^ (1 / p) * q ^ (1 / q) / r ^ (1 / r) := by
  have hpqr : p + q = p * q / r := by
    have hmul : (p + q) / (p * q) = 1 / r := by
      rw [hinv]
      field_simp
      ring
    field_simp at hmul ⊢
    linarith
  have hnum : (p + q) ^ (1 / p + 1 / q) =
      (p ^ (1 / p) * p ^ (1 / q)) * (q ^ (1 / p) * q ^ (1 / q)) / r ^ (1 / r) := by
    rw [hpqr, ← hinv, Real.div_rpow (mul_pos hp hq).le hr.le, Real.mul_rpow hp.le hq.le,
      hinv, Real.rpow_add hp, Real.rpow_add hq]
  have hqp : q ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
  have hpq : p ^ (1 / q) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  rw [sukochevZaninConst_def, hnum]
  field_simp

/-- For positive `p` and `q`, `sukochevZaninConst p q` is strictly greater than `1`. -/
theorem one_lt_sukochevZaninConst {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    1 < sukochevZaninConst p q := by
  rw [sukochevZaninConst_def, one_lt_div (mul_pos (Real.rpow_pos_of_pos hq _)
    (Real.rpow_pos_of_pos hp _))]
  have h1 : q ^ (1 / p) < (p + q) ^ (1 / p) :=
    Real.rpow_lt_rpow hq.le (lt_add_of_pos_left q hp) (one_div_pos.mpr hp)
  have h2 : p ^ (1 / q) < (p + q) ^ (1 / q) :=
    Real.rpow_lt_rpow hp.le (lt_add_of_pos_right p hq) (one_div_pos.mpr hq)
  have hmul : q ^ (1 / p) * p ^ (1 / q) < (p + q) ^ (1 / p) * (p + q) ^ (1 / q) :=
    mul_lt_mul' h1.le h2 (Real.rpow_pos_of_pos hp (1 / q)).le
      (Real.rpow_pos_of_pos (add_pos hp hq) (1 / p))
  rwa [← Real.rpow_add (add_pos hp hq)] at hmul

/-- For positive `p` and `q`, `sukochevZaninConst p q` is strictly positive. -/
theorem sukochevZaninConst_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < sukochevZaninConst p q :=
  zero_lt_one.trans (one_lt_sukochevZaninConst hp hq)

end SukochevZaninConst

/-! ### Renormalized weak Schatten quantity -/

section RenormalizedWeakSchatten

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Extended renormalized weak Schatten quasi-gauge
$\sup_{t > 0} (pt)^{1/p} \mu(t, T)$ in `ℝ≥0∞` for `0 < p` (and `⊤` otherwise). -/
def renormWeakSchattenENorm (p : ℝ) (T : E →L[𝕜] F) : ℝ≥0∞ :=
  if 0 < p then
    ⨆ t : Set.Ioi (0 : ℝ), ENNReal.ofReal ((p * (t : ℝ)) ^ (1 / p) * singularValueStep T t)
  else ⊤

/-- Real-valued renormalized weak Schatten quasi-norm `(renormWeakSchattenENorm p T).toReal`
(`0` when `renormWeakSchattenENorm p T = ⊤`, in particular when `p ≤ 0`). -/
def renormWeakSchattenNorm (p : ℝ) (T : E →L[𝕜] F) : ℝ :=
  (renormWeakSchattenENorm p T).toReal

/-- Definitional unfolding of `renormWeakSchattenENorm`. -/
theorem renormWeakSchattenENorm_def (p : ℝ) (T : E →L[𝕜] F) :
    renormWeakSchattenENorm p T =
      if 0 < p then
        ⨆ t : Set.Ioi (0 : ℝ), ENNReal.ofReal ((p * (t : ℝ)) ^ (1 / p) * singularValueStep T t)
      else ⊤ := by
  rw [renormWeakSchattenENorm]

/-- Definitional unfolding of `renormWeakSchattenNorm`. -/
theorem renormWeakSchattenNorm_def (p : ℝ) (T : E →L[𝕜] F) :
    renormWeakSchattenNorm p T = (renormWeakSchattenENorm p T).toReal := by
  rw [renormWeakSchattenNorm]

@[simp, grind =]
theorem renormWeakSchattenENorm_of_nonpos {p : ℝ} (hp : p ≤ 0) (T : E →L[𝕜] F) :
    renormWeakSchattenENorm p T = ⊤ := by
  rw [renormWeakSchattenENorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hp)]

@[simp]
theorem renormWeakSchattenNorm_of_nonpos {p : ℝ} (hp : p ≤ 0) (T : E →L[𝕜] F) :
    renormWeakSchattenNorm p T = 0 := by
  simp [renormWeakSchattenNorm_def, hp]

/-- Evaluation of `renormWeakSchattenENorm` for positive `p`. -/
theorem renormWeakSchattenENorm_of_pos {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) :
    renormWeakSchattenENorm p T =
      ⨆ t : Set.Ioi (0 : ℝ), ENNReal.ofReal ((p * (t : ℝ)) ^ (1 / p) * singularValueStep T t) := by
  rw [renormWeakSchattenENorm_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h]

/-- Nonnegativity of `renormWeakSchattenNorm`. -/
theorem renormWeakSchattenNorm_nonneg (p : ℝ) (T : E →L[𝕜] F) :
    0 ≤ renormWeakSchattenNorm p T :=
  ENNReal.toReal_nonneg

/-- Rescaled supremum formula $\sup_{t > 0} t^{1/p} \mu(t / p, T)$ for `renormWeakSchattenENorm`
when `0 < p`. -/
theorem renormWeakSchattenENorm_eq_iSup_div {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) :
    renormWeakSchattenENorm p T =
      ⨆ t : Set.Ioi (0 : ℝ), ENNReal.ofReal ((t : ℝ) ^ (1 / p) * singularValueStep T (t / p)) := by
  rw [renormWeakSchattenENorm_of_pos hp]
  refine le_antisymm (iSup_le fun t ↦ ?_) (iSup_le fun t ↦ ?_)
  · let u : Set.Ioi (0 : ℝ) := ⟨p * (t : ℝ), Set.mem_Ioi.mpr (mul_pos hp (Set.mem_Ioi.mp t.2))⟩
    have hu : (p * (t : ℝ)) ^ (1 / p) * singularValueStep T t =
        (u : ℝ) ^ (1 / p) * singularValueStep T ((u : ℝ) / p) := by
      simp [u, mul_div_cancel_left₀ _ hp.ne']
    rw [hu]
    exact le_iSup (fun s : Set.Ioi (0 : ℝ) ↦
      ENNReal.ofReal ((s : ℝ) ^ (1 / p) * singularValueStep T (s / p))) u
  · let u : Set.Ioi (0 : ℝ) := ⟨(t : ℝ) / p, Set.mem_Ioi.mpr (div_pos (Set.mem_Ioi.mp t.2) hp)⟩
    have hu : (t : ℝ) ^ (1 / p) * singularValueStep T ((t : ℝ) / p) =
        (p * (u : ℝ)) ^ (1 / p) * singularValueStep T (u : ℝ) := by
      simp [u, mul_div_cancel₀ _ hp.ne']
    rw [hu]
    exact le_iSup (fun s : Set.Ioi (0 : ℝ) ↦
      ENNReal.ofReal ((p * (s : ℝ)) ^ (1 / p) * singularValueStep T s)) u

/-- Relation between `renormWeakSchattenENorm` and `weakSchattenENorm` for `0 < p`. -/
theorem renormWeakSchattenENorm_eq_rpow_mul_weakSchattenENorm {p : ℝ} (hp : 0 < p)
    (T : E →L[𝕜] F) :
    renormWeakSchattenENorm p T = ENNReal.ofReal (p ^ (1 / p)) * T.weakSchattenENorm p := by
  rw [renormWeakSchattenENorm_of_pos hp, ← weakSchattenStepENorm_eq_weakSchattenENorm p T,
    weakSchattenStepENorm_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h, ENNReal.mul_iSup]
  congr 1
  ext t
  have ht0 : 0 ≤ (t : ℝ) := (Set.mem_Ioi.mp t.2).le
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _), ← mul_assoc,
    ← Real.mul_rpow hp.le ht0]

/-- Unconditional relation `renormWeakSchattenNorm p T = p ^ (1 / p) * T.weakSchattenNorm p`. -/
theorem renormWeakSchattenNorm_eq_rpow_mul_weakSchattenNorm (p : ℝ) (T : E →L[𝕜] F) :
    renormWeakSchattenNorm p T = p ^ (1 / p) * T.weakSchattenNorm p := by
  by_cases hp : 0 < p
  · rw [renormWeakSchattenNorm_def, renormWeakSchattenENorm_eq_rpow_mul_weakSchattenENorm hp,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hp.le _), weakSchattenNorm_def]
  · have hle : p ≤ 0 := not_lt.mp hp
    rw [renormWeakSchattenNorm_of_nonpos hle, weakSchattenNorm_of_nonpos hle, mul_zero]

/-- An operator belongs to the weak Schatten class $\mathcal{S}_{p,\infty}$ if and only if its
extended renormalized weak Schatten gauge is finite. -/
theorem memWeakSchatten_iff_renormWeakSchattenENorm_ne_top (p : ℝ) (T : E →L[𝕜] F) :
    T.MemWeakSchatten p ↔ renormWeakSchattenENorm p T ≠ ⊤ := by
  by_cases hp : 0 < p
  · rw [memWeakSchatten_iff_weakSchattenENorm_ne_top,
      renormWeakSchattenENorm_eq_rpow_mul_weakSchattenENorm hp]
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (p ^ (1 / p)) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hp _)
    exact ⟨fun hne ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne,
      fun hne htop ↦ hne (by rw [htop, ENNReal.mul_top hpos.ne'])⟩
  · have hle : p ≤ 0 := not_lt.mp hp
    rw [memWeakSchatten_iff_weakSchattenENorm_ne_top, weakSchattenENorm_of_nonpos hle,
      renormWeakSchattenENorm_of_nonpos hle]

private theorem renorm_mul_singularValueStep_le {p : ℝ} {T : E →L[𝕜] F}
    (hT : T.MemWeakSchatten p) {t : ℝ} (ht : 0 < t) :
    (p * t) ^ (1 / p) * singularValueStep T t ≤ renormWeakSchattenNorm p T := by
  have hle : ENNReal.ofReal ((p * t) ^ (1 / p) * singularValueStep T t) ≤
      renormWeakSchattenENorm p T := by
    rw [renormWeakSchattenENorm_of_pos hT.pos]
    exact le_iSup (fun s : Set.Ioi (0 : ℝ) ↦
      ENNReal.ofReal ((p * (s : ℝ)) ^ (1 / p) * singularValueStep T s))
      ⟨t, Set.mem_Ioi.mpr ht⟩
  have hnonneg : 0 ≤ (p * t) ^ (1 / p) * singularValueStep T t :=
    mul_nonneg (Real.rpow_nonneg (mul_pos hT.pos ht).le _) (singularValueStep_nonneg T t)
  have htoReal := ENNReal.toReal_mono
    ((memWeakSchatten_iff_renormWeakSchattenENorm_ne_top p T).mp hT) hle
  rwa [ENNReal.toReal_ofReal hnonneg, ← renormWeakSchattenNorm_def] at htoReal

/-- Boundedness above of `{(p * t)^{1/p} \mu(t, T) : t > 0}` when `T` belongs to
$\mathcal{S}_{p,\infty}$. -/
theorem bddAbove_renormWeakSchatten_of_memWeakSchatten {p : ℝ} {T : E →L[𝕜] F}
    (hT : T.MemWeakSchatten p) :
    BddAbove ((fun t : ℝ ↦ (p * t) ^ (1 / p) * singularValueStep T t) '' Set.Ioi 0) := by
  refine ⟨renormWeakSchattenNorm p T, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact renorm_mul_singularValueStep_le hT (Set.mem_Ioi.mp ht)

/-- Identification of `renormWeakSchattenNorm p T` with the real supremum
$\sup_{t > 0} (pt)^{1/p} \mu(t, T)$ for `T.MemWeakSchatten p`. -/
theorem renormWeakSchattenNorm_eq_sSup {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemWeakSchatten p) :
    renormWeakSchattenNorm p T =
      sSup ((fun t : ℝ ↦ (p * t) ^ (1 / p) * singularValueStep T t) '' Set.Ioi 0) := by
  set S : Set ℝ := (fun t : ℝ ↦ (p * t) ^ (1 / p) * singularValueStep T t) '' Set.Ioi 0
  have hne : S.Nonempty :=
    ⟨(p * 1) ^ (1 / p) * singularValueStep T 1, 1, Set.mem_Ioi.mpr zero_lt_one, rfl⟩
  have hbdd : BddAbove S := bddAbove_renormWeakSchatten_of_memWeakSchatten hT
  refine le_antisymm ?_ (csSup_le hne ?_)
  · have hstep_le : renormWeakSchattenENorm p T ≤ ENNReal.ofReal (sSup S) := by
      rw [renormWeakSchattenENorm_of_pos hT.pos]
      exact iSup_le fun t ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨(t : ℝ), t.2, rfl⟩)
    have hS_nonneg : 0 ≤ sSup S := by
      have h1_nonneg : 0 ≤ (p * 1) ^ (1 / p) * singularValueStep T 1 :=
        mul_nonneg (Real.rpow_nonneg (mul_pos hT.pos zero_lt_one).le _)
          (singularValueStep_nonneg T 1)
      exact h1_nonneg.trans (le_csSup hbdd ⟨1, Set.mem_Ioi.mpr zero_lt_one, rfl⟩)
    simpa [renormWeakSchattenNorm_def, ENNReal.toReal_ofReal hS_nonneg] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hstep_le
  · rintro _ ⟨t, ht, rfl⟩
    exact renorm_mul_singularValueStep_le hT (Set.mem_Ioi.mp ht)

private theorem renormWeakSchatten_image_div_eq {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) :
    (fun t : ℝ ↦ t ^ (1 / p) * singularValueStep T (t / p)) '' Set.Ioi 0 =
      (fun t : ℝ ↦ (p * t) ^ (1 / p) * singularValueStep T t) '' Set.Ioi 0 := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t / p, Set.mem_Ioi.mpr (div_pos (Set.mem_Ioi.mp ht) hp), ?_⟩
    dsimp only
    rw [mul_div_cancel₀ _ hp.ne']
  · rintro ⟨t, ht, rfl⟩
    refine ⟨p * t, Set.mem_Ioi.mpr (mul_pos hp (Set.mem_Ioi.mp ht)), ?_⟩
    dsimp only
    rw [mul_div_cancel_left₀ _ hp.ne']

/-- Identification of `renormWeakSchattenNorm p T` with the real supremum
$\sup_{t > 0} t^{1/p} \mu(t / p, T)$ for `T.MemWeakSchatten p`. -/
theorem renormWeakSchattenNorm_eq_sSup_div {p : ℝ} {T : E →L[𝕜] F} (hT : T.MemWeakSchatten p) :
    renormWeakSchattenNorm p T =
      sSup ((fun t : ℝ ↦ t ^ (1 / p) * singularValueStep T (t / p)) '' Set.Ioi 0) := by
  rw [renormWeakSchatten_image_div_eq hT.pos, renormWeakSchattenNorm_eq_sSup hT]

@[simp]
theorem renormWeakSchattenENorm_zero {p : ℝ} (hp : 0 < p) :
    renormWeakSchattenENorm p (0 : E →L[𝕜] F) = 0 := by
  rw [renormWeakSchattenENorm_eq_rpow_mul_weakSchattenENorm hp, weakSchattenENorm_zero hp, mul_zero]

@[simp]
theorem renormWeakSchattenNorm_zero (p : ℝ) :
    renormWeakSchattenNorm p (0 : E →L[𝕜] F) = 0 := by
  rw [renormWeakSchattenNorm_eq_rpow_mul_weakSchattenNorm, weakSchattenNorm_zero, mul_zero]

/-- Positive homogeneity of `renormWeakSchattenENorm` for `0 < p`. -/
theorem renormWeakSchattenENorm_smul {p : ℝ} (hp : 0 < p) (c : 𝕜) (T : E →L[𝕜] F) :
    renormWeakSchattenENorm p (c • T) = ‖c‖ₑ * renormWeakSchattenENorm p T := by
  rw [renormWeakSchattenENorm_eq_rpow_mul_weakSchattenENorm hp, weakSchattenENorm_smul hp,
    renormWeakSchattenENorm_eq_rpow_mul_weakSchattenENorm hp]
  ring

/-- Positive homogeneity of `renormWeakSchattenNorm`. -/
theorem renormWeakSchattenNorm_smul (p : ℝ) (c : 𝕜) (T : E →L[𝕜] F) :
    renormWeakSchattenNorm p (c • T) = ‖c‖ * renormWeakSchattenNorm p T := by
  by_cases hp : 0 < p
  · rw [renormWeakSchattenNorm_eq_rpow_mul_weakSchattenNorm, weakSchattenNorm_smul hp,
      renormWeakSchattenNorm_eq_rpow_mul_weakSchattenNorm]
    ring
  · have hle : p ≤ 0 := not_lt.mp hp
    rw [renormWeakSchattenNorm_of_nonpos hle, renormWeakSchattenNorm_of_nonpos hle, mul_zero]

@[simp]
theorem renormWeakSchattenENorm_neg (p : ℝ) (T : E →L[𝕜] F) :
    renormWeakSchattenENorm p (-T) = renormWeakSchattenENorm p T := by
  by_cases hp : 0 < p
  · rw [renormWeakSchattenENorm_eq_rpow_mul_weakSchattenENorm hp, weakSchattenENorm_neg,
      renormWeakSchattenENorm_eq_rpow_mul_weakSchattenENorm hp]
  · have hle : p ≤ 0 := not_lt.mp hp
    rw [renormWeakSchattenENorm_of_nonpos hle, renormWeakSchattenENorm_of_nonpos hle]

@[simp]
theorem renormWeakSchattenNorm_neg (p : ℝ) (T : E →L[𝕜] F) :
    renormWeakSchattenNorm p (-T) = renormWeakSchattenNorm p T := by
  simp [renormWeakSchattenNorm_def]

end RenormalizedWeakSchatten

section RenormalizedWeakSchattenHilbert

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

@[simp]
theorem renormWeakSchattenENorm_adjoint (p : ℝ) (T : E →L[𝕜] F) :
    renormWeakSchattenENorm p (T†) = renormWeakSchattenENorm p T := by
  by_cases hp : 0 < p
  · rw [renormWeakSchattenENorm_eq_rpow_mul_weakSchattenENorm hp, weakSchattenENorm_adjoint,
      renormWeakSchattenENorm_eq_rpow_mul_weakSchattenENorm hp]
  · have hle : p ≤ 0 := not_lt.mp hp
    rw [renormWeakSchattenENorm_of_nonpos hle, renormWeakSchattenENorm_of_nonpos hle]

@[simp]
theorem renormWeakSchattenNorm_adjoint (p : ℝ) (T : E →L[𝕜] F) :
    renormWeakSchattenNorm p (T†) = renormWeakSchattenNorm p T := by
  simp [renormWeakSchattenNorm_def]

@[simp]
theorem renormWeakSchattenENorm_modulus (p : ℝ) (T : E →L[𝕜] F) :
    renormWeakSchattenENorm p T.modulus = renormWeakSchattenENorm p T := by
  by_cases hp : 0 < p
  · rw [renormWeakSchattenENorm_eq_rpow_mul_weakSchattenENorm hp, weakSchattenENorm_modulus,
      renormWeakSchattenENorm_eq_rpow_mul_weakSchattenENorm hp]
  · have hle : p ≤ 0 := not_lt.mp hp
    rw [renormWeakSchattenENorm_of_nonpos hle, renormWeakSchattenENorm_of_nonpos hle]

@[simp]
theorem renormWeakSchattenNorm_modulus (p : ℝ) (T : E →L[𝕜] F) :
    renormWeakSchattenNorm p T.modulus = renormWeakSchattenNorm p T := by
  simp [renormWeakSchattenNorm_def]

end RenormalizedWeakSchattenHilbert

/-! ### Renormalized Hölder inequality and Sukochev–Zanin inequality -/

section RenormalizedHolder

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Pointwise renormalized submultiplicativity for singular-value step functions: for `0 < p`,
`0 < q`, `0 < r` with `1 / r = 1 / p + 1 / q`, and `0 ≤ t`,
`t ^ (1 / r) * singularValueStep (T ∘L S) (t / r) ≤`
`(t ^ (1 / p) * singularValueStep T (t / p)) * (t ^ (1 / q) * singularValueStep S (t / q))`. -/
theorem rpow_mul_singularValueStep_div_comp_le {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hinv : 1 / r = 1 / p + 1 / q) (T : F →L[𝕜] G) (S : E →L[𝕜] F) {t : ℝ} (ht : 0 ≤ t) :
    t ^ (1 / r) * singularValueStep (T ∘L S) (t / r) ≤
      (t ^ (1 / p) * singularValueStep T (t / p)) *
        (t ^ (1 / q) * singularValueStep S (t / q)) := by
  have htr : t / r = t / p + t / q := by
    have h := congr_arg (t * ·) hinv
    simp only [one_div, mul_add] at h
    simpa only [div_eq_mul_inv] using h
  have hpow : t ^ (1 / r) = t ^ (1 / p) * t ^ (1 / q) := by
    have hne : 1 / p + 1 / q ≠ 0 := by
      rw [← hinv]
      exact (one_div_pos.mpr hr).ne'
    rw [hinv, Real.rpow_add' ht hne]
  have hstep := singularValueStep_comp_add_le_mul T S (div_nonneg ht hp.le) (div_nonneg ht hq.le)
  rw [htr, hpow]
  calc (t ^ (1 / p) * t ^ (1 / q)) * singularValueStep (T ∘L S) (t / p + t / q)
      ≤ (t ^ (1 / p) * t ^ (1 / q)) *
          (singularValueStep T (t / p) * singularValueStep S (t / q)) :=
        mul_le_mul_of_nonneg_left hstep
          (mul_nonneg (Real.rpow_nonneg ht _) (Real.rpow_nonneg ht _))
    _ = (t ^ (1 / p) * singularValueStep T (t / p)) *
          (t ^ (1 / q) * singularValueStep S (t / q)) := by ring

/-- Renormalized weak Schatten Hölder inequality in `ℝ≥0∞`: for `0 < p`, `0 < q`, `0 < r`
with `1 / r = 1 / p + 1 / q`,
`renormWeakSchattenENorm r (T ∘L S) ≤ renormWeakSchattenENorm p T * renormWeakSchattenENorm q S`. -/
theorem renormWeakSchattenENorm_comp_le {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hinv : 1 / r = 1 / p + 1 / q) (T : F →L[𝕜] G) (S : E →L[𝕜] F) :
    renormWeakSchattenENorm r (T ∘L S) ≤
      renormWeakSchattenENorm p T * renormWeakSchattenENorm q S := by
  rw [renormWeakSchattenENorm_eq_iSup_div hr, renormWeakSchattenENorm_eq_iSup_div hp,
    renormWeakSchattenENorm_eq_iSup_div hq]
  refine iSup_le fun t ↦ ?_
  have ht0 : 0 ≤ (t : ℝ) := (Set.mem_Ioi.mp t.2).le
  have hpt := rpow_mul_singularValueStep_div_comp_le hp hq hr hinv T S ht0
  have h1 : 0 ≤ (t : ℝ) ^ (1 / p) * singularValueStep T (t / p) :=
    mul_nonneg (Real.rpow_nonneg ht0 _) (singularValueStep_nonneg T _)
  calc ENNReal.ofReal ((t : ℝ) ^ (1 / r) * singularValueStep (T ∘L S) (t / r))
      ≤ ENNReal.ofReal (((t : ℝ) ^ (1 / p) * singularValueStep T (t / p)) *
          ((t : ℝ) ^ (1 / q) * singularValueStep S (t / q))) := ENNReal.ofReal_le_ofReal hpt
    _ = ENNReal.ofReal ((t : ℝ) ^ (1 / p) * singularValueStep T (t / p)) *
          ENNReal.ofReal ((t : ℝ) ^ (1 / q) * singularValueStep S (t / q)) :=
        ENNReal.ofReal_mul h1
    _ ≤ (⨆ s : Set.Ioi (0 : ℝ),
            ENNReal.ofReal ((s : ℝ) ^ (1 / p) * singularValueStep T (s / p))) *
          (⨆ s : Set.Ioi (0 : ℝ),
            ENNReal.ofReal ((s : ℝ) ^ (1 / q) * singularValueStep S (s / q))) :=
        mul_le_mul'
          (le_iSup (fun s : Set.Ioi (0 : ℝ) ↦
            ENNReal.ofReal ((s : ℝ) ^ (1 / p) * singularValueStep T (s / p))) t)
          (le_iSup (fun s : Set.Ioi (0 : ℝ) ↦
            ENNReal.ofReal ((s : ℝ) ^ (1 / q) * singularValueStep S (s / q))) t)

/-- Weak Schatten ideal closure under composition for exponents `0 < p, q, r` satisfying
`1 / r = 1 / p + 1 / q`. -/
theorem MemWeakSchatten.comp_of_inv_add {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hinv : 1 / r = 1 / p + 1 / q) {T : F →L[𝕜] G} {S : E →L[𝕜] F}
    (hT : T.MemWeakSchatten p) (hS : S.MemWeakSchatten q) :
    (T ∘L S).MemWeakSchatten r := by
  rw [memWeakSchatten_iff_renormWeakSchattenENorm_ne_top]
  have hT_top : renormWeakSchattenENorm p T ≠ ⊤ :=
    (memWeakSchatten_iff_renormWeakSchattenENorm_ne_top p T).mp hT
  have hS_top : renormWeakSchattenENorm q S ≠ ⊤ :=
    (memWeakSchatten_iff_renormWeakSchattenENorm_ne_top q S).mp hS
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hT_top hS_top)
    (renormWeakSchattenENorm_comp_le hp hq hr hinv T S)

/-- Renormalized weak Schatten Hölder inequality in `ℝ`: for `0 < p`, `0 < q`, `0 < r` with
`1 / r = 1 / p + 1 / q`, `T.MemWeakSchatten p`, and `S.MemWeakSchatten q`,
`renormWeakSchattenNorm r (T ∘L S) ≤ renormWeakSchattenNorm p T * renormWeakSchattenNorm q S`. -/
theorem renormWeakSchattenNorm_comp_le {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hinv : 1 / r = 1 / p + 1 / q) {T : F →L[𝕜] G} {S : E →L[𝕜] F}
    (hT : T.MemWeakSchatten p) (hS : S.MemWeakSchatten q) :
    renormWeakSchattenNorm r (T ∘L S) ≤
      renormWeakSchattenNorm p T * renormWeakSchattenNorm q S := by
  rw [renormWeakSchattenNorm_def, renormWeakSchattenNorm_def, renormWeakSchattenNorm_def,
    ← ENNReal.toReal_mul]
  have hT_top : renormWeakSchattenENorm p T ≠ ⊤ :=
    (memWeakSchatten_iff_renormWeakSchattenENorm_ne_top p T).mp hT
  have hS_top : renormWeakSchattenENorm q S ≠ ⊤ :=
    (memWeakSchatten_iff_renormWeakSchattenENorm_ne_top q S).mp hS
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hT_top hS_top)
    (renormWeakSchattenENorm_comp_le hp hq hr hinv T S)

/-- Sukochev–Zanin weak Schatten Hölder inequality in `ℝ≥0∞`: for `0 < p`, `0 < q`, `0 < r`
with `1 / r = 1 / p + 1 / q`,
`(T ∘L S).weakSchattenENorm r ≤`
`ENNReal.ofReal (sukochevZaninConst p q) * T.weakSchattenENorm p * S.weakSchattenENorm q`. -/
theorem sukochevZanin_weakSchattenENorm_comp_le {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hinv : 1 / r = 1 / p + 1 / q) (T : F →L[𝕜] G) (S : E →L[𝕜] F) :
    (T ∘L S).weakSchattenENorm r ≤
      ENNReal.ofReal (sukochevZaninConst p q) * T.weakSchattenENorm p * S.weakSchattenENorm q := by
  have h := renormWeakSchattenENorm_comp_le hp hq hr hinv T S
  rw [renormWeakSchattenENorm_eq_rpow_mul_weakSchattenENorm hr,
    renormWeakSchattenENorm_eq_rpow_mul_weakSchattenENorm hp,
    renormWeakSchattenENorm_eq_rpow_mul_weakSchattenENorm hq] at h
  have hrpos : 0 < r ^ (1 / r) := Real.rpow_pos_of_pos hr _
  have hcr0 : ENNReal.ofReal (r ^ (1 / r)) ≠ 0 := (ENNReal.ofReal_pos.mpr hrpos).ne'
  have hcrtop : ENNReal.ofReal (r ^ (1 / r)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul : ENNReal.ofReal (r ^ (1 / r)) * (T ∘L S).weakSchattenENorm r ≤
      ENNReal.ofReal (p ^ (1 / p)) * ENNReal.ofReal (q ^ (1 / q)) *
        (T.weakSchattenENorm p * S.weakSchattenENorm q) :=
    h.trans_eq (by ring)
  have hdiv : (T ∘L S).weakSchattenENorm r ≤
      (ENNReal.ofReal (p ^ (1 / p)) * ENNReal.ofReal (q ^ (1 / q)) *
        (T.weakSchattenENorm p * S.weakSchattenENorm q)) / ENNReal.ofReal (r ^ (1 / r)) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hcr0) (Or.inl hcrtop), mul_comm]
    exact hmul
  have hconst : ENNReal.ofReal (p ^ (1 / p)) * ENNReal.ofReal (q ^ (1 / q)) /
      ENNReal.ofReal (r ^ (1 / r)) = ENNReal.ofReal (sukochevZaninConst p q) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _), ← ENNReal.ofReal_div_of_pos hrpos,
      sukochevZaninConst_eq hp hq hr hinv]
  refine hdiv.trans_eq ?_
  rw [div_eq_mul_inv, mul_right_comm _ (T.weakSchattenENorm p * S.weakSchattenENorm q),
    ← div_eq_mul_inv, hconst, mul_assoc]

/-- Sukochev–Zanin weak Schatten Hölder inequality in `ℝ`: for `0 < p`, `0 < q`, `0 < r` with
`1 / r = 1 / p + 1 / q`, `T.MemWeakSchatten p`, and `S.MemWeakSchatten q`,
`(T ∘L S).weakSchattenNorm r ≤`
`sukochevZaninConst p q * T.weakSchattenNorm p * S.weakSchattenNorm q`. -/
theorem sukochevZanin_weakSchattenNorm_comp_le {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hinv : 1 / r = 1 / p + 1 / q) {T : F →L[𝕜] G} {S : E →L[𝕜] F}
    (hT : T.MemWeakSchatten p) (hS : S.MemWeakSchatten q) :
    (T ∘L S).weakSchattenNorm r ≤
      sukochevZaninConst p q * T.weakSchattenNorm p * S.weakSchattenNorm q := by
  have h := renormWeakSchattenNorm_comp_le hp hq hr hinv hT hS
  rw [renormWeakSchattenNorm_eq_rpow_mul_weakSchattenNorm,
    renormWeakSchattenNorm_eq_rpow_mul_weakSchattenNorm,
    renormWeakSchattenNorm_eq_rpow_mul_weakSchattenNorm] at h
  have hrpow : 0 < r ^ (1 / r) := Real.rpow_pos_of_pos hr _
  calc (T ∘L S).weakSchattenNorm r
      ≤ ((p ^ (1 / p) * T.weakSchattenNorm p) * (q ^ (1 / q) * S.weakSchattenNorm q)) /
          r ^ (1 / r) := (le_div_iff₀' hrpow).mpr h
    _ = (p ^ (1 / p) * q ^ (1 / q) / r ^ (1 / r)) *
          T.weakSchattenNorm p * S.weakSchattenNorm q := by ring
    _ = sukochevZaninConst p q * T.weakSchattenNorm p * S.weakSchattenNorm q := by
        rw [sukochevZaninConst_eq hp hq hr hinv]

end RenormalizedHolder

end ContinuousLinearMap

end Papers.arxiv_2403_17990
