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

public import Papers.arxiv_2408_08130.GeneralizedConvexity
public import Papers.arxiv_2408_08130.ProductionModel

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Quantized Distance Correspondence and Non-Parametric Technology Hulls

Formalization of Section 4.1 and the foundational definitions and characterizations of Section 4.2
of Walter Briec, Stéphane Mussard, and Paola Ravelojaona, *Kolm-Pollack Form, Translation
Homotheticity and Tropical Limit of Production Technologies* (`arXiv:2408.08130`, CC BY 4.0),
in Lean under standard Lean axioms.

## Main declarations

- `sigmaProdMap`, `sigmaProdInvMap`, `expTech`, `erealLog`: product exponential transform
  $\mathbf{e}^{\alpha T}$ and extended logarithm on `ENNReal`.
- `transInput_eq_neg_div_erealLog_farrellInput`, `transOutput_eq_div_erealLog_farrellOutput`,
  `farrellInput_expTech_ne_zero_ne_top`, `farrellOutput_expTech_ne_zero_ne_top`,
  `transInput_toReal_eq_of_mem`, `transOutput_toReal_eq_of_mem`: positive-$\alpha$ correspondence
  between translation distance functions and Farrell efficiency over $\mathbf{e}^{\alpha T}$.
- `IsQAlphaConvex`, `IsQAlphaConvexProd`, `quantizedCanonicalHull`, `sigmaProdConvexHull`,
  `quantizedProdCanonicalHull`, `quantizedCRSTech`, `quantizedVRSTech`:
  $\mathbb{Q}_\alpha$-convexity and quantized CRS/VRS non-parametric production models.
- `expBotAlpha`, `expTopAlpha`, `kpSumBot`, `kpSumTop`, `mem_quantizedCRSTech_iff_withBot`,
  `mem_quantizedCRSTech_iff_withTop`, `mem_quantizedVRSTech_iff_withBot`,
  `mem_quantizedVRSTech_iff_withTop`: $\mathbb{M}_\alpha$-weight characterizations.
- `quantizedVRSTech_eq_sigmaConvexHull_add_cone`, `quantizedCRSTech_eq_canonicalHull_add_cone`,
  `quantizedVRSTech_subset_quantizedCRSTech`, `isStronglyDisposable_quantizedVRSTech`,
  `isStronglyDisposable_quantizedCRSTech`: hull-plus-cone decompositions and free disposability.

## Source correspondence

- §4.1: `sigmaProdMap`, `expTech`, `erealLog`, `transInput_eq_neg_div_erealLog_farrellInput`,
  `transOutput_eq_div_erealLog_farrellOutput`, `transInput_toReal_eq_of_mem`,
  `transOutput_toReal_eq_of_mem`.
- §4.2 (definitions and hulls): `IsQAlphaConvex`, `IsQAlphaConvexProd`, `quantizedCanonicalHull`,
  `quantizedCRSTech`, `quantizedVRSTech`, `mem_quantizedCRSTech_iff_withBot`,
  `mem_quantizedCRSTech_iff_withTop`, `mem_quantizedVRSTech_iff_withBot`,
  `mem_quantizedVRSTech_iff_withTop`, `quantizedVRSTech_eq_sigmaConvexHull_add_cone`,
  `quantizedCRSTech_eq_canonicalHull_add_cone`, `isStronglyDisposable_quantizedVRSTech`,
  `isStronglyDisposable_quantizedCRSTech`.
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2408_08130

/-! ### Part 1: Product Exponential Transform and Distance Correspondence (§4.1) -/

section ProductExpAndDistance

/-- Elementwise product exponential map
$\sigma_\alpha^{\mathrm{prod}}(x, y) = (\sigma_\alpha(x), \sigma_\alpha(y))$. -/
noncomputable def sigmaProdMap {m n : ℕ} (α : ℝ) (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    (Fin m → ℝ) × (Fin n → ℝ) :=
  (sigmaMap α p.1, sigmaMap α p.2)

@[simp, grind =] lemma sigmaProdMap_fst {m n : ℕ} (α : ℝ) (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    (sigmaProdMap α p).1 = sigmaMap α p.1 := rfl
@[simp, grind =] lemma sigmaProdMap_snd {m n : ℕ} (α : ℝ) (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    (sigmaProdMap α p).2 = sigmaMap α p.2 := rfl

/-- Coordinatewise inverse of `sigmaProdMap`, applying $\sigma_\alpha^{-1}$ to each factor. -/
noncomputable def sigmaProdInvMap {m n : ℕ} (α : ℝ) (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    (Fin m → ℝ) × (Fin n → ℝ) :=
  (sigmaInvMap α p.1, sigmaInvMap α p.2)

@[simp, grind =] lemma sigmaProdInvMap_fst {m n : ℕ} (α : ℝ) (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    (sigmaProdInvMap α p).1 = sigmaInvMap α p.1 := rfl
@[simp, grind =] lemma sigmaProdInvMap_snd {m n : ℕ} (α : ℝ) (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    (sigmaProdInvMap α p).2 = sigmaInvMap α p.2 := rfl

lemma sigmaProdInvMap_sigmaProdMap {m n : ℕ} {α : ℝ} (hα : α ≠ 0)
    (p : (Fin m → ℝ) × (Fin n → ℝ)) : sigmaProdInvMap α (sigmaProdMap α p) = p := by
  ext i <;> simp [sigmaProdInvMap, sigmaProdMap, sigmaInvMap_sigmaMap hα]

lemma sigmaProdMap_sigmaProdInvMap {m n : ℕ} {α : ℝ} (hα : α ≠ 0)
    {p : (Fin m → ℝ) × (Fin n → ℝ)} (hp1 : ∀ i, 0 < p.1 i) (hp2 : ∀ j, 0 < p.2 j) :
    sigmaProdMap α (sigmaProdInvMap α p) = p :=
  Prod.ext (sigmaMap_sigmaInvMap hα hp1) (sigmaMap_sigmaInvMap hα hp2)

lemma sigmaProdMap_injective {m n : ℕ} {α : ℝ} (hα : α ≠ 0) :
    Function.Injective (sigmaProdMap (m := m) (n := n) α) := fun p q h ↦ by
  have := congrArg (sigmaProdInvMap α) h
  rwa [sigmaProdInvMap_sigmaProdMap hα p, sigmaProdInvMap_sigmaProdMap hα q] at this

lemma sigmaInvMap_coord {d : ℕ} {α : ℝ} (hα : α ≠ 0) {y : Fin d → ℝ} (hy : ∀ i, 0 < y i)
    (i : Fin d) : sigmaInvMap α y i = (1 / α) * Real.log (y i) := by
  have h := congr_fun (sigmaMap_sigmaInvMap hα hy) i
  rw [sigmaMap_apply] at h
  have hlog := congrArg Real.log h
  rw [Real.log_exp] at hlog
  rw [← hlog]; field_simp [hα]

/-- Transformed technology
$\mathbf{e}^{\alpha T} = \sigma_\alpha^{\mathrm{prod}}(T)$. -/
noncomputable def expTech {m n : ℕ} (α : ℝ) (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  sigmaProdMap α '' T

theorem expTech_def {m n : ℕ} (α : ℝ) (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    expTech α T = sigmaProdMap α '' T := rfl
@[simp, grind =] theorem mem_expTech_iff {m n : ℕ} {α : ℝ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ expTech α T ↔ ∃ q ∈ T, sigmaProdMap α q = p := Iff.rfl
lemma sigmaProdMap_mem_expTech_iff {m n : ℕ} {α : ℝ} (hα : α ≠ 0)
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} {q : (Fin m → ℝ) × (Fin n → ℝ)} :
    sigmaProdMap α q ∈ expTech α T ↔ q ∈ T :=
  (sigmaProdMap_injective hα).mem_set_image

/-- Extended natural logarithm mapping `ENNReal` onto `EReal`, sending $0 \mapsto -\infty$ and
$\infty \mapsto +\infty$. -/
noncomputable def erealLog (r : ENNReal) : EReal :=
  if r = 0 then ⊥ else if r = ⊤ then ⊤ else (Real.log r.toReal : EReal)

theorem erealLog_def (r : ENNReal) :
    erealLog r = if r = 0 then ⊥ else if r = ⊤ then ⊤ else (Real.log r.toReal : EReal) := rfl
@[simp] lemma erealLog_zero : erealLog 0 = ⊥ := by simp [erealLog]
@[simp] lemma erealLog_top : erealLog ⊤ = ⊤ := by simp [erealLog]
lemma erealLog_of_ne_zero_ne_top {r : ENNReal} (hr0 : r ≠ 0) (hrt : r ≠ ⊤) :
    erealLog r = (Real.log r.toReal : EReal) := by simp [erealLog, hr0, hrt]
@[simp] lemma erealLog_ofReal {x : ℝ} (hx : 0 < x) :
    erealLog (ENNReal.ofReal x) = (Real.log x : EReal) := by
  rw [erealLog_of_ne_zero_ne_top (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hx.le]
@[simp] lemma erealLog_one : erealLog 1 = 0 := by simpa using erealLog_ofReal zero_lt_one

lemma erealLog_strictMono : StrictMono erealLog := by
  intro r₁ r₂ hr
  rcases eq_or_ne r₁ 0 with rfl | hr1
  · rcases eq_or_ne r₂ ⊤ with rfl | hr2t
    · simp
    · rw [erealLog_zero, erealLog_of_ne_zero_ne_top hr.ne' hr2t]; exact EReal.bot_lt_coe _
  · rcases eq_or_ne r₂ ⊤ with rfl | hr2t
    · rw [erealLog_top, erealLog_of_ne_zero_ne_top hr1 hr.ne_top]; exact EReal.coe_lt_top _
    · rw [erealLog_of_ne_zero_ne_top hr1 hr.ne_top, erealLog_of_ne_zero_ne_top hr.ne_bot hr2t]
      exact EReal.coe_lt_coe_iff.mpr (Real.log_lt_log (ENNReal.toReal_pos hr1 hr.ne_top)
        ((ENNReal.toReal_lt_toReal hr.ne_top hr2t).mpr hr))

lemma erealLog_mono : Monotone erealLog := erealLog_strictMono.monotone

private lemma neg_coe_mul_bot {c : ℝ} (hc : 0 < c) : -((c : ℝ) : EReal) * ⊥ = ⊤ := by
  rw [← EReal.coe_neg, EReal.coe_mul_bot_of_neg (neg_lt_zero.mpr hc)]

private lemma neg_coe_mul_top {c : ℝ} (hc : 0 < c) : -((c : ℝ) : EReal) * ⊤ = ⊥ := by
  rw [← EReal.coe_neg, EReal.coe_mul_top_of_neg (neg_lt_zero.mpr hc)]

private lemma ereal_neg_coe_mul_le {c : ℝ} (hc : 0 < c) {a b : EReal} (hab : a ≤ b) :
    -((c : ℝ) : EReal) * b ≤ -((c : ℝ) : EReal) * a := by
  cases a using EReal.rec with
  | bot =>
    cases b using EReal.rec with
    | bot => rfl
    | coe b => rw [neg_coe_mul_bot hc]; exact le_top
    | top => rw [neg_coe_mul_top hc, neg_coe_mul_bot hc]; exact bot_le
  | coe a =>
    cases b using EReal.rec with
    | bot => exact absurd hab (not_le_of_gt (EReal.bot_lt_coe a))
    | coe b =>
      have hab' := EReal.coe_le_coe_iff.mp hab
      simp only [← EReal.coe_neg, ← EReal.coe_mul, EReal.coe_le_coe_iff]; nlinarith
    | top => rw [neg_coe_mul_top hc]; exact bot_le
  | top =>
    cases b using EReal.rec with
    | bot => exact absurd hab (not_le_of_gt bot_lt_top)
    | coe b => exact absurd hab (not_le_of_gt (EReal.coe_lt_top b))
    | top => rfl

private lemma ereal_coe_mul_le {c : ℝ} (hc : 0 < c) {a b : EReal} (hab : a ≤ b) :
    ((c : ℝ) : EReal) * a ≤ ((c : ℝ) : EReal) * b := by
  cases a using EReal.rec with
  | bot => rw [EReal.coe_mul_bot_of_pos hc]; exact bot_le
  | coe a =>
    cases b using EReal.rec with
    | bot => exact absurd hab (not_le_of_gt (EReal.bot_lt_coe a))
    | coe b =>
      simp only [← EReal.coe_mul, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hab) hc.le
    | top => rw [EReal.coe_mul_top_of_pos hc]; exact le_top
  | top =>
    cases b using EReal.rec with
    | bot => exact absurd hab (not_le_of_gt bot_lt_top)
    | coe b => exact absurd hab (not_le_of_gt (EReal.coe_lt_top b))
    | top => rfl

private lemma ereal_le_of_forall_sub_le {a : ℝ} {z : EReal}
    (h : ∀ ε : ℝ, 0 < ε → ((a - ε : ℝ) : EReal) ≤ z) : (a : EReal) ≤ z := by
  cases z using EReal.rec with
  | bot => exact absurd (h 1 zero_lt_one) (not_le_of_gt (EReal.bot_lt_coe _))
  | coe z =>
    rw [EReal.coe_le_coe_iff]; by_contra hlt; push Not at hlt
    linarith [EReal.coe_le_coe_iff.mp (h ((a - z) / 2) (by linarith))]
  | top => exact le_top

private lemma sigmaMap_sub_const_eq {d : ℕ} (α : ℝ) (x : Fin d → ℝ) (delta : ℝ) :
    sigmaMap α (fun i ↦ x i - delta) = fun i ↦ Real.exp (-α * delta) * sigmaMap α x i := by
  ext i
  have h : α * (x i - delta) = -α * delta + α * x i := by ring
  simp only [sigmaMap_apply, h, Real.exp_add]

private lemma sigmaMap_add_const_eq {d : ℕ} (α : ℝ) (y : Fin d → ℝ) (delta : ℝ) :
    sigmaMap α (fun j ↦ y j + delta) = fun j ↦ Real.exp (α * delta) * sigmaMap α y j := by
  ext j; simp only [sigmaMap_apply, mul_add, Real.exp_add, mul_comm (Real.exp (α * y j))]

private lemma expTech_input_mem_inv {m n : ℕ} {α : ℝ} (hα : 0 < α) (hm : 1 ≤ m)
    {x : Fin m → ℝ} {y : Fin n → ℝ} {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} {lam : ℝ}
    (hmem : ((fun i ↦ lam * sigmaMap α x i), sigmaMap α y) ∈ expTech α T) :
    0 < lam ∧ ((fun i ↦ x i - (-(1 / α) * Real.log lam)), y) ∈ T := by
  obtain ⟨⟨u, v⟩, huv, heq⟩ := hmem
  have hvy : v = y := sigmaMap_injective hα.ne' (congrArg Prod.snd heq)
  have hui : ∀ i, Real.exp (α * u i) = lam * Real.exp (α * x i) := fun i ↦
    congr_fun (congrArg Prod.fst heq) i
  have hlam_pos : 0 < lam := pos_of_mul_pos_left
    ((hui ⟨0, hm⟩) ▸ Real.exp_pos _) (Real.exp_pos _).le
  have harg : -α * (-(1 / α) * Real.log lam) = Real.log lam := by field_simp [hα.ne']
  have hux : u = fun i ↦ x i - (-(1 / α) * Real.log lam) := by
    apply sigmaMap_injective hα.ne'; ext i
    rw [sigmaMap_sub_const_eq, harg, Real.exp_log hlam_pos]; exact hui i
  exact ⟨hlam_pos, by rwa [← hux, ← hvy]⟩

private lemma expTech_output_mem_inv {m n : ℕ} {α : ℝ} (hα : 0 < α) (hn : 1 ≤ n)
    {x : Fin m → ℝ} {y : Fin n → ℝ} {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} {theta : ℝ}
    (hmem : (sigmaMap α x, (fun j ↦ theta * sigmaMap α y j)) ∈ expTech α T) :
    0 < theta ∧ (x, (fun j ↦ y j + (1 / α) * Real.log theta)) ∈ T := by
  obtain ⟨⟨u, v⟩, huv, heq⟩ := hmem
  have hux : u = x := sigmaMap_injective hα.ne' (congrArg Prod.fst heq)
  have hvj : ∀ j, Real.exp (α * v j) = theta * Real.exp (α * y j) := fun j ↦
    congr_fun (congrArg Prod.snd heq) j
  have htheta_pos : 0 < theta := pos_of_mul_pos_left
    ((hvj ⟨0, hn⟩) ▸ Real.exp_pos _) (Real.exp_pos _).le
  have harg : α * ((1 / α) * Real.log theta) = Real.log theta := by field_simp [hα.ne']
  have hvy : v = fun j ↦ y j + (1 / α) * Real.log theta := by
    apply sigmaMap_injective hα.ne'; ext j
    rw [sigmaMap_add_const_eq, harg, Real.exp_log htheta_pos]; exact hvj j
  exact ⟨htheta_pos, by rwa [← hux, ← hvy]⟩

/-- For $\alpha > 0$, the input translation distance equals $-\frac{1}{\alpha}\ln E_{\mathrm{in}}$
over $\mathbf{e}^{\alpha T}$ for arbitrary $T$, $x$, and $y$. -/
theorem transInput_eq_neg_div_erealLog_farrellInput {m n : ℕ} {α : ℝ} (hα : 0 < α)
    (x : Fin m → ℝ) (y : Fin n → ℝ) (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    transInput x y T = -(((1 / α : ℝ) : EReal)) *
      erealLog (farrellInput (sigmaMap α x) (sigmaMap α y) (expTech α T)) := by
  have hc : 0 < 1 / α := one_div_pos.mpr hα
  set F := farrellInput (sigmaMap α x) (sigmaMap α y) (expTech α T)
  refine le_antisymm ?_ ?_
  · refine sSup_le fun _ ⟨delta, hd, hmem⟩ ↦ hd ▸ ?_
    have hmem_exp : ((fun i ↦ Real.exp (-α * delta) * sigmaMap α x i), sigmaMap α y) ∈
        expTech α T := by
      rw [← sigmaMap_sub_const_eq]; exact (sigmaProdMap_mem_expTech_iff hα.ne').mpr hmem
    have hlog_le : erealLog F ≤ ((-α * delta : ℝ) : EReal) :=
      (erealLog_mono (farrellInput_le_of_mem (Real.exp_pos _).le hmem_exp)).trans_eq
        (by rw [erealLog_ofReal (Real.exp_pos _), Real.log_exp])
    have hmul := ereal_neg_coe_mul_le hc hlog_le
    have heq : -((1 / α : ℝ) : EReal) * ((-α * delta : ℝ) : EReal) = (delta : EReal) := by
      rw [← EReal.coe_neg, ← EReal.coe_mul]; congr 1; field_simp [hα.ne']
    rwa [heq] at hmul
  · rcases eq_or_ne F ⊤ with htop | hntop
    · rw [htop, erealLog_top, neg_coe_mul_top hc]; exact bot_le
    rcases eq_or_ne F 0 with hzero | hnzero
    · rw [hzero, erealLog_zero, neg_coe_mul_bot hc]
      refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
      cases b using EReal.rec with
      | bot => exact bot_le
      | coe r =>
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · have hex : ∃ lam : ℝ, 0 ≤ lam ∧
              ((fun i ↦ lam * sigmaMap α x i), sigmaMap α y) ∈ expTech α T := by
            by_contra hne; push Not at hne
            have hempty : {r : ENNReal | ∃ lam : ℝ, 0 ≤ lam ∧ r = ENNReal.ofReal lam ∧
                ((fun i ↦ lam * sigmaMap α x i), sigmaMap α y) ∈ expTech α T} = ∅ := by
              ext q; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨lam, hlam, rfl, hmem⟩; exact hne lam hlam hmem
            exact hntop (by dsimp only [F]; rw [farrellInput_def, hempty, sInf_empty])
          obtain ⟨_, _, ⟨u, v⟩, huv, heq⟩ := hex
          have hux : u = fun i ↦ x i - (r + 1) := funext fun i ↦ Fin.elim0 i
          have hvy : v = y := sigmaMap_injective hα.ne' (congrArg Prod.snd heq)
          exact (EReal.coe_le_coe_iff.mpr (lt_add_one r).le).trans
            (le_transInput_of_mem (by rwa [← hux, ← hvy]))
        · have hlt : F < ENNReal.ofReal (Real.exp (-α * r)) := by
            rw [hzero]; exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
          obtain ⟨q, ⟨lam, _, rfl, hqmem⟩, hqlt⟩ := sInf_lt_iff.mp hlt
          obtain ⟨hlam_pos, hmemT⟩ := expTech_input_mem_inv hα hm hqmem
          have hlog := Real.log_lt_log hlam_pos ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mp
            hqlt)
          rw [Real.log_exp] at hlog
          have hprod : α * (-(1 / α) * Real.log lam) = -Real.log lam := by field_simp [hα.ne']
          have hlt_r : r < -(1 / α) * Real.log lam := (mul_lt_mul_iff_of_pos_left hα).mp
            (by linarith [hprod, hlog])
          exact (EReal.coe_le_coe_iff.mpr hlt_r.le).trans (le_transInput_of_mem hmemT)
      | top => exact absurd hb (lt_irrefl _)
    · rw [erealLog_of_ne_zero_ne_top hnzero hntop, ← EReal.coe_neg, ← EReal.coe_mul]
      have hFr_pos : 0 < F.toReal := ENNReal.toReal_pos hnzero hntop
      refine ereal_le_of_forall_sub_le fun ε hε ↦ ?_
      let delta := -(1 / α) * Real.log F.toReal - ε
      have hlam_gt : F.toReal < Real.exp (-α * delta) := by
        have harg : -α * delta = Real.log F.toReal + α * ε := by
          dsimp only [delta]; field_simp [hα.ne']; ring
        rw [harg, Real.exp_add, Real.exp_log hFr_pos]
        exact lt_mul_of_one_lt_right hFr_pos (Real.one_lt_exp_iff.mpr (mul_pos hα hε))
      have hF_lt : F < ENNReal.ofReal (Real.exp (-α * delta)) := by
        rw [← ENNReal.ofReal_toReal hntop]
        exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hlam_gt
      obtain ⟨q, ⟨lam, _, rfl, hqmem⟩, hqlt⟩ := sInf_lt_iff.mp hF_lt
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · obtain ⟨⟨u, v⟩, huv, heq⟩ := hqmem
        have hux : u = fun i ↦ x i - delta := funext fun i ↦ Fin.elim0 i
        have hvy : v = y := sigmaMap_injective hα.ne' (congrArg Prod.snd heq)
        exact le_transInput_of_mem (delta := delta) (by rwa [← hux, ← hvy])
      · obtain ⟨hlam_pos, hmemT⟩ := expTech_input_mem_inv hα hm hqmem
        have hlog := Real.log_lt_log hlam_pos ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mp
          hqlt)
        rw [Real.log_exp] at hlog
        have hprod : α * (-(1 / α) * Real.log lam) = -Real.log lam := by field_simp [hα.ne']
        have hlt_d : delta < -(1 / α) * Real.log lam := (mul_lt_mul_iff_of_pos_left hα).mp
          (by linarith [hprod, hlog])
        exact (EReal.coe_le_coe_iff.mpr hlt_d.le).trans (le_transInput_of_mem hmemT)

/-- For $\alpha > 0$, the output translation distance equals $\frac{1}{\alpha}\ln E_{\mathrm{out}}$
over $\mathbf{e}^{\alpha T}$ for arbitrary $T$, $x$, and $y$. -/
theorem transOutput_eq_div_erealLog_farrellOutput {m n : ℕ} {α : ℝ} (hα : 0 < α)
    (x : Fin m → ℝ) (y : Fin n → ℝ) (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    transOutput x y T = ((1 / α : ℝ) : EReal) *
      erealLog (farrellOutput (sigmaMap α x) (sigmaMap α y) (expTech α T)) := by
  have hc : 0 < 1 / α := one_div_pos.mpr hα
  set G := farrellOutput (sigmaMap α x) (sigmaMap α y) (expTech α T)
  refine le_antisymm ?_ ?_
  · refine sSup_le fun _ ⟨delta, hd, hmem⟩ ↦ hd ▸ ?_
    have hmem_exp : (sigmaMap α x, (fun j ↦ Real.exp (α * delta) * sigmaMap α y j)) ∈
        expTech α T := by
      rw [← sigmaMap_add_const_eq]; exact (sigmaProdMap_mem_expTech_iff hα.ne').mpr hmem
    have hlog_le : ((α * delta : ℝ) : EReal) ≤ erealLog G := by
      have h1 := erealLog_mono (le_farrellOutput_of_mem (Real.exp_pos (α * delta)).le hmem_exp)
      rw [erealLog_ofReal (Real.exp_pos _), Real.log_exp] at h1
      exact h1
    have hmul := ereal_coe_mul_le hc hlog_le
    have heq : ((1 / α : ℝ) : EReal) * ((α * delta : ℝ) : EReal) = (delta : EReal) := by
      rw [← EReal.coe_mul]; congr 1; field_simp [hα.ne']
    rwa [heq] at hmul
  · rcases eq_or_ne G 0 with hzero | hnzero
    · rw [hzero, erealLog_zero, EReal.coe_mul_bot_of_pos hc]; exact bot_le
    rcases eq_or_ne G ⊤ with htop | hntop
    · rw [htop, erealLog_top, EReal.coe_mul_top_of_pos hc]
      refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
      cases b using EReal.rec with
      | bot => exact bot_le
      | coe r =>
        have hlt : ENNReal.ofReal (Real.exp (α * r)) < G := by
          rw [htop]; exact ENNReal.ofReal_lt_top
        obtain ⟨q, ⟨theta, _, rfl, hqmem⟩, hqlt⟩ := lt_sSup_iff.mp hlt
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · obtain ⟨⟨u, v⟩, huv, heq⟩ := hqmem
          have hux : u = x := sigmaMap_injective hα.ne' (congrArg Prod.fst heq)
          have hvy : v = fun j ↦ y j + r := funext fun j ↦ Fin.elim0 j
          exact le_transOutput_of_mem (delta := r) (by rwa [← hux, ← hvy])
        · obtain ⟨htheta_pos, hmemT⟩ := expTech_output_mem_inv hα hn hqmem
          have hlog := Real.log_lt_log (Real.exp_pos _) ((ENNReal.ofReal_lt_ofReal_iff
            htheta_pos).mp hqlt)
          rw [Real.log_exp] at hlog
          have hprod : α * ((1 / α) * Real.log theta) = Real.log theta := by field_simp [hα.ne']
          have hlt_r : r < (1 / α) * Real.log theta := (mul_lt_mul_iff_of_pos_left hα).mp
            (by linarith [hprod, hlog])
          exact (EReal.coe_le_coe_iff.mpr hlt_r.le).trans (le_transOutput_of_mem hmemT)
      | top => exact absurd hb (lt_irrefl _)
    · rw [erealLog_of_ne_zero_ne_top hnzero hntop, ← EReal.coe_mul]
      have hGr_pos : 0 < G.toReal := ENNReal.toReal_pos hnzero hntop
      refine ereal_le_of_forall_sub_le fun ε hε ↦ ?_
      let delta := (1 / α) * Real.log G.toReal - ε
      have htheta_lt : Real.exp (α * delta) < G.toReal := by
        have harg : α * delta = Real.log G.toReal - α * ε := by
          dsimp only [delta]; field_simp [hα.ne']
        rw [harg, Real.exp_sub, Real.exp_log hGr_pos]
        exact div_lt_self hGr_pos (Real.one_lt_exp_iff.mpr (mul_pos hα hε))
      have hlt_G : ENNReal.ofReal (Real.exp (α * delta)) < G := by
        rw [← ENNReal.ofReal_toReal hntop]
        exact (ENNReal.ofReal_lt_ofReal_iff hGr_pos).mpr htheta_lt
      obtain ⟨q, ⟨theta, _, rfl, hqmem⟩, hqlt⟩ := lt_sSup_iff.mp hlt_G
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain ⟨⟨u, v⟩, huv, heq⟩ := hqmem
        have hux : u = x := sigmaMap_injective hα.ne' (congrArg Prod.fst heq)
        have hvy : v = fun j ↦ y j + delta := funext fun j ↦ Fin.elim0 j
        exact le_transOutput_of_mem (delta := delta) (by rwa [← hux, ← hvy])
      · obtain ⟨htheta_pos, hmemT⟩ := expTech_output_mem_inv hα hn hqmem
        have hlog := Real.log_lt_log (Real.exp_pos _) ((ENNReal.ofReal_lt_ofReal_iff
          htheta_pos).mp hqlt)
        rw [Real.log_exp] at hlog
        have hprod : α * ((1 / α) * Real.log theta) = Real.log theta := by field_simp [hα.ne']
        have hlt_d : delta < (1 / α) * Real.log theta := (mul_lt_mul_iff_of_pos_left hα).mp
          (by linarith [hprod, hlog])
        exact (EReal.coe_le_coe_iff.mpr hlt_d.le).trans (le_transOutput_of_mem hmemT)

/-- For $\alpha > 0$, $1 \le m$, $T \in \mathcal{T}$, and $(x, y) \in T$, the Farrell input score
over $\mathbf{e}^{\alpha T}$ is finite and strictly positive. -/
theorem farrellInput_expTech_ne_zero_ne_top {m n : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α)
    {x : Fin m → ℝ} {y : Fin n → ℝ} {T : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    [IsProductionTech T] (hmem : (x, y) ∈ T) :
    farrellInput (sigmaMap α x) (sigmaMap α y) (expTech α T) ≠ 0 ∧
      farrellInput (sigmaMap α x) (sigmaMap α y) (expTech α T) ≠ ⊤ := by
  have hfin := transInput_attained_of_mem hm hmem
  have h1 := farrellInput_le_one_of_mem ((sigmaProdMap_mem_expTech_iff hα.ne').mpr hmem)
  refine ⟨fun hz ↦ hfin.2.1 ?_, (lt_of_le_of_lt h1 ENNReal.one_lt_top).ne⟩
  rw [transInput_eq_neg_div_erealLog_farrellInput hα, hz, erealLog_zero,
    neg_coe_mul_bot (one_div_pos.mpr hα)]

/-- For $\alpha > 0$, $1 \le n$, $T \in \mathcal{T}$, and $(x, y) \in T$, the Farrell output score
over $\mathbf{e}^{\alpha T}$ is finite and strictly positive. -/
theorem farrellOutput_expTech_ne_zero_ne_top {m n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {x : Fin m → ℝ} {y : Fin n → ℝ} {T : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    [IsProductionTech T] (hmem : (x, y) ∈ T) :
    farrellOutput (sigmaMap α x) (sigmaMap α y) (expTech α T) ≠ 0 ∧
      farrellOutput (sigmaMap α x) (sigmaMap α y) (expTech α T) ≠ ⊤ := by
  have hfin := transOutput_attained_of_mem hn hmem
  have h1 := one_le_farrellOutput_of_mem ((sigmaProdMap_mem_expTech_iff hα.ne').mpr hmem)
  refine ⟨(lt_of_lt_of_le zero_lt_one h1).ne', fun ht ↦ hfin.2.1 ?_⟩
  rw [transOutput_eq_div_erealLog_farrellOutput hα, ht, erealLog_top,
    EReal.coe_mul_top_of_pos (one_div_pos.mpr hα)]

/-- Real-valued input distance equality for $\alpha > 0$, $1 \le m$, $T \in \mathcal{T}$, and
$(x, y) \in T$. -/
theorem transInput_toReal_eq_of_mem {m n : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α)
    {x : Fin m → ℝ} {y : Fin n → ℝ} {T : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    [IsProductionTech T] (hmem : (x, y) ∈ T) :
    (transInput x y T).toReal =
      -(1 / α) * Real.log (farrellInput (sigmaMap α x) (sigmaMap α y) (expTech α T)).toReal := by
  obtain ⟨hz, ht⟩ := farrellInput_expTech_ne_zero_ne_top hm hα hmem
  rw [transInput_eq_neg_div_erealLog_farrellInput hα, erealLog_of_ne_zero_ne_top hz ht,
    ← EReal.coe_neg, ← EReal.coe_mul, EReal.toReal_coe]

/-- Real-valued output distance equality for $\alpha > 0$, $1 \le n$, $T \in \mathcal{T}$, and
$(x, y) \in T$. -/
theorem transOutput_toReal_eq_of_mem {m n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    {x : Fin m → ℝ} {y : Fin n → ℝ} {T : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    [IsProductionTech T] (hmem : (x, y) ∈ T) :
    (transOutput x y T).toReal =
      (1 / α) * Real.log (farrellOutput (sigmaMap α x) (sigmaMap α y) (expTech α T)).toReal := by
  obtain ⟨hz, ht⟩ := farrellOutput_expTech_ne_zero_ne_top hn hα hmem
  rw [transOutput_eq_div_erealLog_farrellOutput hα, erealLog_of_ne_zero_ne_top hz ht,
    ← EReal.coe_mul, EReal.toReal_coe]

end ProductExpAndDistance

/-! ### Part 2: Quantized Convexity, Hulls, and $\mathbb{M}_\alpha$ Forms (§4.2a) -/

section QuantizedModelsFoundation

/-- $\mathbb{Q}_\alpha$-convexity: $C \subseteq \mathbb{R}^d$ is $\mathbb{Q}_\alpha$-convex
when $\sigma_\alpha(C)$ is convex in $\mathbb{R}^d$. -/
def IsQAlphaConvex {d : ℕ} (α : ℝ) (C : Set (Fin d → ℝ)) : Prop :=
  Convex ℝ (sigmaMap α '' C)
theorem isQAlphaConvex_def {d : ℕ} (α : ℝ) (C : Set (Fin d → ℝ)) :
    IsQAlphaConvex α C = Convex ℝ (sigmaMap α '' C) := rfl

/-- For $\alpha \neq 0$, $\mathbb{Q}_\alpha$-convexity coincides with $\psi_\alpha$-convexity. -/
theorem isQAlphaConvex_iff_isPsiConvex {d : ℕ} {α : ℝ} (hα : α ≠ 0) (C : Set (Fin d → ℝ)) :
    IsQAlphaConvex α C ↔ IsPsiConvex α C :=
  (isPsiConvex_iff_convex_sigmaMap hα C).symm

/-- Product $\mathbb{Q}_\alpha$-convexity: $T \subseteq \mathbb{R}^m \times \mathbb{R}^n$ is
$\mathbb{Q}_\alpha$-convex when $\sigma_\alpha^{\mathrm{prod}}(T)$ is convex. -/
def IsQAlphaConvexProd {m n : ℕ} (α : ℝ) (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) : Prop :=
  Convex ℝ (sigmaProdMap α '' T)
theorem isQAlphaConvexProd_def {m n : ℕ} (α : ℝ) (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    IsQAlphaConvexProd α T = Convex ℝ (sigmaProdMap α '' T) := rfl

/-- Product $\mathbb{Q}_\alpha$-convexity implies $\mathbb{Q}_\alpha$-convexity of every
input correspondence fiber $L(y)$. -/
theorem IsQAlphaConvexProd.inputCorr {m n : ℕ} {α : ℝ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hT : IsQAlphaConvexProd α T) (y : Fin n → ℝ) :
    IsQAlphaConvex α (inputCorr T y) := by
  by_cases hα : α = 0
  · subst hα; rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, _, rfl⟩ a b _ _ hab
    refine ⟨x₁, hx₁, ?_⟩; ext i; simp [sigmaMap_apply, show a + b = 1 from hab]
  · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
    obtain ⟨⟨x, y'⟩, hxy', heq⟩ := hT ⟨(x₁, y), hx₁, rfl⟩ ⟨(x₂, y), hx₂, rfl⟩ ha hb hab
    have hy' : sigmaMap α y' = sigmaMap α y := by
      simpa [sigmaProdMap, ← add_smul, hab] using congrArg Prod.snd heq
    rw [sigmaMap_injective hα hy'] at hxy'
    exact ⟨x, hxy', congrArg Prod.fst heq⟩

/-- Product $\mathbb{Q}_\alpha$-convexity implies $\mathbb{Q}_\alpha$-convexity of every
output correspondence fiber $P(x)$. -/
theorem IsQAlphaConvexProd.outputCorr {m n : ℕ} {α : ℝ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hT : IsQAlphaConvexProd α T) (x : Fin m → ℝ) :
    IsQAlphaConvex α (outputCorr T x) := by
  by_cases hα : α = 0
  · subst hα; rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, _, rfl⟩ a b _ _ hab
    refine ⟨y₁, hy₁, ?_⟩; ext j; simp [sigmaMap_apply, show a + b = 1 from hab]
  · rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
    obtain ⟨⟨x', y⟩, hx'y, heq⟩ := hT ⟨(x, y₁), hy₁, rfl⟩ ⟨(x, y₂), hy₂, rfl⟩ ha hb hab
    have hx' : sigmaMap α x' = sigmaMap α x := by
      simpa [sigmaProdMap, ← add_smul, hab] using congrArg Prod.fst heq
    rw [sigmaMap_injective hα hx'] at hx'y
    exact ⟨y, hx'y, congrArg Prod.snd heq⟩

/-- The $\mathbb{Q}_\alpha$-canonical hull $Cc^{\sigma_\alpha}(A)$ generated by
$A : \mathrm{Fin}\,l \to \mathbb{R}^d$. -/
noncomputable def quantizedCanonicalHull {l d : ℕ} (α : ℝ) (A : Fin l → Fin d → ℝ) :
    Set (Fin d → ℝ) :=
  {z | ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (∃ k, 0 < s k) ∧
    ∀ i, z i = (1 / α) * Real.log (∑ k, s k * Real.exp (α * A k i))}
theorem quantizedCanonicalHull_def {l d : ℕ} (α : ℝ) (A : Fin l → Fin d → ℝ) :
    quantizedCanonicalHull α A = {z | ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (∃ k, 0 < s k) ∧
      ∀ i, z i = (1 / α) * Real.log (∑ k, s k * Real.exp (α * A k i))} := rfl
theorem mem_quantizedCanonicalHull_iff {l d : ℕ} {α : ℝ} {A : Fin l → Fin d → ℝ}
    {z : Fin d → ℝ} :
    z ∈ quantizedCanonicalHull α A ↔ ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (∃ k, 0 < s k) ∧
      ∀ i, z i = (1 / α) * Real.log (∑ k, s k * Real.exp (α * A k i)) := Iff.rfl

lemma exists_pos_of_sum_eq_one {l : ℕ} {s : Fin l → ℝ} (hs0 : ∀ k, 0 ≤ s k)
    (hs1 : ∑ k, s k = 1) : ∃ k, 0 < s k := by
  by_contra hne; push Not at hne
  linarith [Finset.sum_eq_zero fun k (_ : k ∈ Finset.univ) ↦ le_antisymm (hne k) (hs0 k)]

lemma sum_mul_exp_pos {l : ℕ} {s : Fin l → ℝ} (hs0 : ∀ k, 0 ≤ s k)
    (hspos : ∃ k, 0 < s k) (f : Fin l → ℝ) : 0 < ∑ k, s k * Real.exp (f k) := by
  obtain ⟨k₀, hk₀⟩ := hspos
  exact lt_of_lt_of_le (mul_pos hk₀ (Real.exp_pos (f k₀)))
    (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hs0 k) (Real.exp_pos (f k)).le)
      (Finset.mem_univ k₀))

theorem sigmaConvexHull_subset_quantizedCanonicalHull {l d : ℕ} (α : ℝ) (A : Fin l → Fin d → ℝ) :
    sigmaConvexHull α A ⊆ quantizedCanonicalHull α A :=
  fun _ ⟨s, hs0, hs1, hzi⟩ ↦ ⟨s, hs0, exists_pos_of_sum_eq_one hs0 hs1, hzi⟩

/-- Product $\sigma_\alpha$-convex hull $Co^{\sigma_\alpha}(A)$ in
$\mathbb{R}^m \times \mathbb{R}^n$. -/
noncomputable def sigmaProdConvexHull {l m n : ℕ} (α : ℝ)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  {p | ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (∑ k, s k = 1) ∧
    (∀ i, p.1 i = (1 / α) * Real.log (∑ k, s k * Real.exp (α * (A k).1 i))) ∧
    (∀ j, p.2 j = (1 / α) * Real.log (∑ k, s k * Real.exp (α * (A k).2 j)))}

/-- Product $\mathbb{Q}_\alpha$-canonical hull $Cc^{\sigma_\alpha}(A)$ in
$\mathbb{R}^m \times \mathbb{R}^n$. -/
noncomputable def quantizedProdCanonicalHull {l m n : ℕ} (α : ℝ)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  {p | ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (∃ k, 0 < s k) ∧
    (∀ i, p.1 i = (1 / α) * Real.log (∑ k, s k * Real.exp (α * (A k).1 i))) ∧
    (∀ j, p.2 j = (1 / α) * Real.log (∑ k, s k * Real.exp (α * (A k).2 j)))}

/-- Homeomorphism identifying $\mathbb{R}^m \times \mathbb{R}^n$ with $\mathbb{R}^{m+n}$. -/
def prodJoinHomeo (m n : ℕ) : ((Fin m → ℝ) × (Fin n → ℝ)) ≃ₜ (Fin (m + n) → ℝ) where
  toFun p := Fin.append p.1 p.2
  invFun q := (fun i ↦ q (Fin.castAdd n i), fun j ↦ q (Fin.natAdd m j))
  left_inv p := by ext i <;> simp [Fin.append_left, Fin.append_right]
  right_inv q := by ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  continuous_toFun := by
    rw [continuous_pi_iff]; intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · have h : (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
          Fin.append p.1 p.2 (Fin.castAdd n i)) = fun p ↦ p.1 i :=
        funext fun p ↦ Fin.append_left p.1 p.2 i
      rw [h]; exact (continuous_apply i).comp continuous_fst
    · have h : (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦
          Fin.append p.1 p.2 (Fin.natAdd m j)) = fun p ↦ p.2 j :=
        funext fun p ↦ Fin.append_right p.1 p.2 j
      rw [h]; exact (continuous_apply j).comp continuous_snd
  continuous_invFun := (continuous_pi fun i ↦ continuous_apply _).prodMk
    (continuous_pi fun j ↦ continuous_apply _)

theorem sigmaProdConvexHull_eq_preimage_sigmaConvexHull {l m n : ℕ} (α : ℝ)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    sigmaProdConvexHull α A = (prodJoinHomeo m n) ⁻¹'
      sigmaConvexHull α (fun k ↦ prodJoinHomeo m n (A k)) := by
  ext ⟨x, y⟩
  dsimp only [sigmaProdConvexHull, Set.mem_ofPred_eq, Set.mem_preimage, prodJoinHomeo]
  constructor
  · rintro ⟨s, hs0, hs1, hxi, hyj⟩
    refine ⟨s, hs0, hs1, fun k ↦ ?_⟩
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa [Fin.append_left] using hxi i
    · simpa [Fin.append_right] using hyj j
  · rintro ⟨s, hs0, hs1, hxy⟩
    refine ⟨s, hs0, hs1, fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa [Fin.append_left] using hxy (Fin.castAdd n i)
    · simpa [Fin.append_right] using hxy (Fin.natAdd m j)

theorem quantizedProdCanonicalHull_eq_preimage_quantizedCanonicalHull {l m n : ℕ} (α : ℝ)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    quantizedProdCanonicalHull α A = (prodJoinHomeo m n) ⁻¹'
      quantizedCanonicalHull α (fun k ↦ prodJoinHomeo m n (A k)) := by
  ext ⟨x, y⟩
  dsimp only [quantizedProdCanonicalHull, Set.mem_ofPred_eq, Set.mem_preimage,
    quantizedCanonicalHull, prodJoinHomeo]
  constructor
  · rintro ⟨s, hs0, hspos, hxi, hyj⟩
    refine ⟨s, hs0, hspos, fun k ↦ ?_⟩
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa [Fin.append_left] using hxi i
    · simpa [Fin.append_right] using hyj j
  · rintro ⟨s, hs0, hspos, hxy⟩
    refine ⟨s, hs0, hspos, fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa [Fin.append_left] using hxy (Fin.castAdd n i)
    · simpa [Fin.append_right] using hxy (Fin.natAdd m j)

/-- Quantized CRS non-parametric production technology $T_{\mathbb{Q}_\alpha, C}(A)$. -/
noncomputable def quantizedCRSTech {l m n : ℕ} (α : ℝ)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  {p | p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
    ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (∃ k, 0 < s k) ∧
      (∀ i, (1 / α) * Real.log (∑ k, s k * Real.exp (α * (A k).1 i)) ≤ p.1 i) ∧
      (∀ j, p.2 j ≤ (1 / α) * Real.log (∑ k, s k * Real.exp (α * (A k).2 j)))}
theorem quantizedCRSTech_def {l m n : ℕ} (α : ℝ) (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    quantizedCRSTech α A = {p | p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (∃ k, 0 < s k) ∧
        (∀ i, (1 / α) * Real.log (∑ k, s k * Real.exp (α * (A k).1 i)) ≤ p.1 i) ∧
        (∀ j, p.2 j ≤ (1 / α) * Real.log (∑ k, s k * Real.exp (α * (A k).2 j)))} := rfl
theorem mem_quantizedCRSTech_iff {l m n : ℕ} {α : ℝ}
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ quantizedCRSTech α A ↔ p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (∃ k, 0 < s k) ∧
        (∀ i, (1 / α) * Real.log (∑ k, s k * Real.exp (α * (A k).1 i)) ≤ p.1 i) ∧
        (∀ j, p.2 j ≤ (1 / α) * Real.log (∑ k, s k * Real.exp (α * (A k).2 j))) := Iff.rfl

/-- Quantized VRS non-parametric production technology $T_{\mathbb{Q}_\alpha, V}(A)$. -/
noncomputable def quantizedVRSTech {l m n : ℕ} (α : ℝ)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  {p | p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
    ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (∑ k, s k = 1) ∧
      (∀ i, (1 / α) * Real.log (∑ k, s k * Real.exp (α * (A k).1 i)) ≤ p.1 i) ∧
      (∀ j, p.2 j ≤ (1 / α) * Real.log (∑ k, s k * Real.exp (α * (A k).2 j)))}
theorem quantizedVRSTech_def {l m n : ℕ} (α : ℝ) (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    quantizedVRSTech α A = {p | p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (∑ k, s k = 1) ∧
        (∀ i, (1 / α) * Real.log (∑ k, s k * Real.exp (α * (A k).1 i)) ≤ p.1 i) ∧
        (∀ j, p.2 j ≤ (1 / α) * Real.log (∑ k, s k * Real.exp (α * (A k).2 j)))} := rfl
theorem mem_quantizedVRSTech_iff {l m n : ℕ} {α : ℝ}
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ quantizedVRSTech α A ↔ p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (∑ k, s k = 1) ∧
        (∀ i, (1 / α) * Real.log (∑ k, s k * Real.exp (α * (A k).1 i)) ≤ p.1 i) ∧
        (∀ j, p.2 j ≤ (1 / α) * Real.log (∑ k, s k * Real.exp (α * (A k).2 j))) := Iff.rfl

theorem quantizedVRSTech_subset_quantizedCRSTech {l m n : ℕ} (α : ℝ)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    quantizedVRSTech α A ⊆ quantizedCRSTech α A :=
  fun _ ⟨hp1, hp2, s, hs0, hs1, hle, hge⟩ ↦
    ⟨hp1, hp2, s, hs0, exists_pos_of_sum_eq_one hs0 hs1, hle, hge⟩

/-- Scalar $\varsigma_\alpha$ extended to $\mathbb{M}_\alpha = \mathbb{R} \cup \{-\infty\}$
for $\alpha > 0$. -/
noncomputable def expBotAlpha (α : ℝ) : WithBot ℝ → ℝ
  | ⊥ => 0
  | (r : ℝ) => Real.exp (α * r)
@[simp] lemma expBotAlpha_bot (α : ℝ) : expBotAlpha α ⊥ = 0 := rfl
@[simp] lemma expBotAlpha_coe (α r : ℝ) : expBotAlpha α (r : WithBot ℝ) = Real.exp (α * r) := rfl
lemma expBotAlpha_nonneg (α : ℝ) (t : WithBot ℝ) : 0 ≤ expBotAlpha α t := by
  cases t using WithBot.recBotCoe <;> simp [(Real.exp_pos _).le]
lemma expBotAlpha_add (α : ℝ) (t : WithBot ℝ) (a : ℝ) :
    expBotAlpha α (t + (a : WithBot ℝ)) = expBotAlpha α t * Real.exp (α * a) := by
  cases t using WithBot.recBotCoe <;> simp [← WithBot.coe_add, mul_add, Real.exp_add]

/-- Scalar $\varsigma_\alpha$ extended to $\mathbb{M}_\alpha = \mathbb{R} \cup \{+\infty\}$
for $\alpha < 0$. -/
noncomputable def expTopAlpha (α : ℝ) : WithTop ℝ → ℝ
  | ⊤ => 0
  | (r : ℝ) => Real.exp (α * r)
@[simp] lemma expTopAlpha_top (α : ℝ) : expTopAlpha α ⊤ = 0 := rfl
@[simp] lemma expTopAlpha_coe (α r : ℝ) : expTopAlpha α (r : WithTop ℝ) = Real.exp (α * r) := rfl
lemma expTopAlpha_nonneg (α : ℝ) (t : WithTop ℝ) : 0 ≤ expTopAlpha α t := by
  cases t using WithTop.recTopCoe <;> simp [(Real.exp_pos _).le]
lemma expTopAlpha_add (α : ℝ) (t : WithTop ℝ) (a : ℝ) :
    expTopAlpha α (t + (a : WithTop ℝ)) = expTopAlpha α t * Real.exp (α * a) := by
  cases t using WithTop.recTopCoe <;> simp [← WithTop.coe_add, mul_add, Real.exp_add]

/-- Finite Kolm–Pollack sum $\stackrel{\alpha}{\bigoplus}_{k \in [\ell]} f_k$ valued in
$\mathbb{M}_\alpha = \mathbb{R} \cup \{-\infty\}$. -/
noncomputable def kpSumBot {l : ℕ} (α : ℝ) (f : Fin l → WithBot ℝ) : WithBot ℝ :=
  let S := ∑ k, expBotAlpha α (f k)
  if S = 0 then ⊥ else WithBot.some ((1 / α) * Real.log S)
theorem kpSumBot_def {l : ℕ} (α : ℝ) (f : Fin l → WithBot ℝ) :
    kpSumBot α f = let S := ∑ k, expBotAlpha α (f k)
      if S = 0 then ⊥ else WithBot.some ((1 / α) * Real.log S) := rfl

/-- Finite Kolm–Pollack sum $\stackrel{\alpha}{\bigoplus}_{k \in [\ell]} f_k$ valued in
$\mathbb{M}_\alpha = \mathbb{R} \cup \{+\infty\}$. -/
noncomputable def kpSumTop {l : ℕ} (α : ℝ) (f : Fin l → WithTop ℝ) : WithTop ℝ :=
  let S := ∑ k, expTopAlpha α (f k)
  if S = 0 then ⊤ else WithTop.some ((1 / α) * Real.log S)
theorem kpSumTop_def {l : ℕ} (α : ℝ) (f : Fin l → WithTop ℝ) :
    kpSumTop α f = let S := ∑ k, expTopAlpha α (f k)
      if S = 0 then ⊤ else WithTop.some ((1 / α) * Real.log S) := rfl

lemma kpSumBot_shift_eq_of_exists {l : ℕ} (α : ℝ) {t : Fin l → WithBot ℝ}
    (ht : ∃ k, t k ≠ ⊥) (a : Fin l → ℝ) :
    kpSumBot α (fun k ↦ t k + (a k : WithBot ℝ)) =
      WithBot.some ((1 / α) * Real.log (∑ k, expBotAlpha α (t k) * Real.exp (α * a k))) := by
  have hspos : 0 < ∑ k, expBotAlpha α (t k) * Real.exp (α * a k) := by
    obtain ⟨k₀, hk₀⟩ := ht
    cases htk : t k₀ using WithBot.recBotCoe with
    | bot => exact absurd htk hk₀
    | coe r =>
      exact lt_of_lt_of_le (mul_pos (by simp [htk, Real.exp_pos]) (Real.exp_pos _))
        (Finset.single_le_sum (fun k _ ↦ mul_nonneg (expBotAlpha_nonneg α (t k))
          (Real.exp_pos _).le) (Finset.mem_univ k₀))
  simp only [kpSumBot, expBotAlpha_add, hspos.ne', ↓reduceIte]

lemma kpSumTop_shift_eq_of_exists {l : ℕ} (α : ℝ) {t : Fin l → WithTop ℝ}
    (ht : ∃ k, t k ≠ ⊤) (a : Fin l → ℝ) :
    kpSumTop α (fun k ↦ t k + (a k : WithTop ℝ)) =
      WithTop.some ((1 / α) * Real.log (∑ k, expTopAlpha α (t k) * Real.exp (α * a k))) := by
  have hspos : 0 < ∑ k, expTopAlpha α (t k) * Real.exp (α * a k) := by
    obtain ⟨k₀, hk₀⟩ := ht
    cases htk : t k₀ using WithTop.recTopCoe with
    | top => exact absurd htk hk₀
    | coe r =>
      exact lt_of_lt_of_le (mul_pos (by simp [htk, Real.exp_pos]) (Real.exp_pos _))
        (Finset.single_le_sum (fun k _ ↦ mul_nonneg (expTopAlpha_nonneg α (t k))
          (Real.exp_pos _).le) (Finset.mem_univ k₀))
  simp only [kpSumTop, expTopAlpha_add, hspos.ne', ↓reduceIte]

lemma kpSumBot_eq_zero_iff {l : ℕ} {α : ℝ} (hα : α ≠ 0) (t : Fin l → WithBot ℝ) :
    kpSumBot α t = (0 : WithBot ℝ) ↔ ∑ k, expBotAlpha α (t k) = 1 := by
  simp only [kpSumBot]; split_ifs with hs
  · exact ⟨fun h ↦ absurd h WithBot.bot_ne_zero, fun h ↦ by linarith⟩
  · have hs_pos : 0 < ∑ k, expBotAlpha α (t k) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ expBotAlpha_nonneg α (t k)) (Ne.symm hs)
    rw [← WithBot.coe_zero, WithBot.coe_eq_coe, mul_eq_zero, one_div, inv_eq_zero,
      or_iff_right hα, Real.log_eq_zero]
    exact ⟨fun h ↦ by rcases h with h | h | h <;> linarith, fun h ↦ Or.inr (Or.inl h)⟩

lemma kpSumTop_eq_zero_iff {l : ℕ} {α : ℝ} (hα : α ≠ 0) (t : Fin l → WithTop ℝ) :
    kpSumTop α t = (0 : WithTop ℝ) ↔ ∑ k, expTopAlpha α (t k) = 1 := by
  simp only [kpSumTop]; split_ifs with hs
  · exact ⟨fun h ↦ absurd h WithTop.top_ne_zero, fun h ↦ by linarith⟩
  · have hs_pos : 0 < ∑ k, expTopAlpha α (t k) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ expTopAlpha_nonneg α (t k)) (Ne.symm hs)
    rw [← WithTop.coe_zero, WithTop.coe_eq_coe, mul_eq_zero, one_div, inv_eq_zero,
      or_iff_right hα, Real.log_eq_zero]
    exact ⟨fun h ↦ by rcases h with h | h | h <;> linarith, fun h ↦ Or.inr (Or.inl h)⟩

private lemma exists_withBot_weights {l : ℕ} {α : ℝ} (hα : α ≠ 0) {s : Fin l → ℝ}
    (hs0 : ∀ k, 0 ≤ s k) (hspos : ∃ k, 0 < s k) :
    ∃ t : Fin l → WithBot ℝ, (∃ k, t k ≠ ⊥) ∧ ∀ k, expBotAlpha α (t k) = s k := by
  classical
  let t : Fin l → WithBot ℝ := fun k ↦ if s k = 0 then ⊥ else
    (((1 / α) * Real.log (s k) : ℝ) : WithBot ℝ)
  obtain ⟨k₀, hk₀⟩ := hspos
  refine ⟨t, ⟨k₀, ?_⟩, fun k ↦ ?_⟩
  · dsimp only [t]; split_ifs with hk; · exact absurd hk hk₀.ne'
    · exact WithBot.coe_ne_bot
  · dsimp only [t]; split_ifs with hk
    · simp [hk]
    · simp only [expBotAlpha_coe, ← mul_assoc, mul_one_div_cancel hα, one_mul]
      exact Real.exp_log (lt_of_le_of_ne (hs0 k) (Ne.symm hk))

private lemma exists_withTop_weights {l : ℕ} {α : ℝ} (hα : α ≠ 0) {s : Fin l → ℝ}
    (hs0 : ∀ k, 0 ≤ s k) (hspos : ∃ k, 0 < s k) :
    ∃ t : Fin l → WithTop ℝ, (∃ k, t k ≠ ⊤) ∧ ∀ k, expTopAlpha α (t k) = s k := by
  classical
  let t : Fin l → WithTop ℝ := fun k ↦ if s k = 0 then ⊤ else
    (((1 / α) * Real.log (s k) : ℝ) : WithTop ℝ)
  obtain ⟨k₀, hk₀⟩ := hspos
  refine ⟨t, ⟨k₀, ?_⟩, fun k ↦ ?_⟩
  · dsimp only [t]; split_ifs with hk; · exact absurd hk hk₀.ne'
    · exact WithTop.coe_ne_top
  · dsimp only [t]; split_ifs with hk
    · simp [hk]
    · simp only [expTopAlpha_coe, ← mul_assoc, mul_one_div_cancel hα, one_mul]
      exact Real.exp_log (lt_of_le_of_ne (hs0 k) (Ne.symm hk))

/-- $\mathbb{M}_\alpha$-weight ($\mathbb{R} \cup \{-\infty\}$) characterization of
$T_{\mathbb{Q}_\alpha, C}(A)$ for $\alpha > 0$. -/
theorem mem_quantizedCRSTech_iff_withBot {l m n : ℕ} {α : ℝ} (hα : 0 < α)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ quantizedCRSTech α A ↔ p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ t : Fin l → WithBot ℝ, (∃ k, t k ≠ ⊥) ∧
        (∀ i, kpSumBot α (fun k ↦ t k + ((A k).1 i : WithBot ℝ)) ≤ (p.1 i : WithBot ℝ)) ∧
        (∀ j, (p.2 j : WithBot ℝ) ≤ kpSumBot α (fun k ↦ t k + ((A k).2 j : WithBot ℝ))) := by
  constructor
  · rintro ⟨hp1, hp2, s, hs0, hspos, hle, hge⟩
    obtain ⟨t, htne, htexp⟩ := exists_withBot_weights hα.ne' hs0 hspos
    refine ⟨hp1, hp2, t, htne, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [kpSumBot_shift_eq_of_exists α htne]; simp_rw [htexp]
      exact WithBot.coe_le_coe.mpr (hle i)
    · rw [kpSumBot_shift_eq_of_exists α htne]; simp_rw [htexp]
      exact WithBot.coe_le_coe.mpr (hge j)
  · rintro ⟨hp1, hp2, t, htne, hle, hge⟩
    refine ⟨hp1, hp2, fun k ↦ expBotAlpha α (t k), fun k ↦ expBotAlpha_nonneg α (t k), ?_,
      fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨k₀, hk₀⟩ := htne
      cases htk : t k₀ using WithBot.recBotCoe with
      | bot => exact absurd htk hk₀
      | coe r => exact ⟨k₀, by simp [htk, Real.exp_pos]⟩
    · have hi := hle i; rw [kpSumBot_shift_eq_of_exists α htne] at hi
      exact WithBot.coe_le_coe.mp hi
    · have hj := hge j; rw [kpSumBot_shift_eq_of_exists α htne] at hj
      exact WithBot.coe_le_coe.mp hj

/-- $\mathbb{M}_\alpha$-weight ($\mathbb{R} \cup \{+\infty\}$) characterization of
$T_{\mathbb{Q}_\alpha, C}(A)$ for $\alpha < 0$. -/
theorem mem_quantizedCRSTech_iff_withTop {l m n : ℕ} {α : ℝ} (hα : α < 0)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ quantizedCRSTech α A ↔ p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ t : Fin l → WithTop ℝ, (∃ k, t k ≠ ⊤) ∧
        (∀ i, kpSumTop α (fun k ↦ t k + ((A k).1 i : WithTop ℝ)) ≤ (p.1 i : WithTop ℝ)) ∧
        (∀ j, (p.2 j : WithTop ℝ) ≤ kpSumTop α (fun k ↦ t k + ((A k).2 j : WithTop ℝ))) := by
  constructor
  · rintro ⟨hp1, hp2, s, hs0, hspos, hle, hge⟩
    obtain ⟨t, htne, htexp⟩ := exists_withTop_weights hα.ne hs0 hspos
    refine ⟨hp1, hp2, t, htne, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [kpSumTop_shift_eq_of_exists α htne]; simp_rw [htexp]
      exact WithTop.coe_le_coe.mpr (hle i)
    · rw [kpSumTop_shift_eq_of_exists α htne]; simp_rw [htexp]
      exact WithTop.coe_le_coe.mpr (hge j)
  · rintro ⟨hp1, hp2, t, htne, hle, hge⟩
    refine ⟨hp1, hp2, fun k ↦ expTopAlpha α (t k), fun k ↦ expTopAlpha_nonneg α (t k), ?_,
      fun i ↦ ?_, fun j ↦ ?_⟩
    · obtain ⟨k₀, hk₀⟩ := htne
      cases htk : t k₀ using WithTop.recTopCoe with
      | top => exact absurd htk hk₀
      | coe r => exact ⟨k₀, by simp [htk, Real.exp_pos]⟩
    · have hi := hle i; rw [kpSumTop_shift_eq_of_exists α htne] at hi
      exact WithTop.coe_le_coe.mp hi
    · have hj := hge j; rw [kpSumTop_shift_eq_of_exists α htne] at hj
      exact WithTop.coe_le_coe.mp hj

/-- $\mathbb{M}_\alpha$-weight ($\mathbb{R} \cup \{-\infty\}$) characterization of
$T_{\mathbb{Q}_\alpha, V}(A)$ for $\alpha > 0$. -/
theorem mem_quantizedVRSTech_iff_withBot {l m n : ℕ} {α : ℝ} (hα : 0 < α)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ quantizedVRSTech α A ↔ p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ t : Fin l → WithBot ℝ, kpSumBot α t = (0 : WithBot ℝ) ∧
        (∀ i, kpSumBot α (fun k ↦ t k + ((A k).1 i : WithBot ℝ)) ≤ (p.1 i : WithBot ℝ)) ∧
        (∀ j, (p.2 j : WithBot ℝ) ≤ kpSumBot α (fun k ↦ t k + ((A k).2 j : WithBot ℝ))) := by
  constructor
  · rintro ⟨hp1, hp2, s, hs0, hs1, hle, hge⟩
    obtain ⟨t, htne, htexp⟩ := exists_withBot_weights hα.ne' hs0 (exists_pos_of_sum_eq_one hs0 hs1)
    refine ⟨hp1, hp2, t, (kpSumBot_eq_zero_iff hα.ne' t).mpr (by simpa [htexp] using hs1),
      fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [kpSumBot_shift_eq_of_exists α htne]; simp_rw [htexp]
      exact WithBot.coe_le_coe.mpr (hle i)
    · rw [kpSumBot_shift_eq_of_exists α htne]; simp_rw [htexp]
      exact WithBot.coe_le_coe.mpr (hge j)
  · rintro ⟨hp1, hp2, t, ht0, hle, hge⟩
    have hs1 : ∑ k, expBotAlpha α (t k) = 1 := (kpSumBot_eq_zero_iff hα.ne' t).mp ht0
    have hs0 : ∀ k, 0 ≤ expBotAlpha α (t k) := fun k ↦ expBotAlpha_nonneg α (t k)
    obtain ⟨k₀, hk₀⟩ := exists_pos_of_sum_eq_one hs0 hs1
    have htne : ∃ k, t k ≠ ⊥ := ⟨k₀, fun h ↦ by simp [h] at hk₀⟩
    refine ⟨hp1, hp2, fun k ↦ expBotAlpha α (t k), hs0, hs1, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := hle i; rw [kpSumBot_shift_eq_of_exists α htne] at hi
      exact WithBot.coe_le_coe.mp hi
    · have hj := hge j; rw [kpSumBot_shift_eq_of_exists α htne] at hj
      exact WithBot.coe_le_coe.mp hj

/-- $\mathbb{M}_\alpha$-weight ($\mathbb{R} \cup \{+\infty\}$) characterization of
$T_{\mathbb{Q}_\alpha, V}(A)$ for $\alpha < 0$. -/
theorem mem_quantizedVRSTech_iff_withTop {l m n : ℕ} {α : ℝ} (hα : α < 0)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ quantizedVRSTech α A ↔ p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ t : Fin l → WithTop ℝ, kpSumTop α t = (0 : WithTop ℝ) ∧
        (∀ i, kpSumTop α (fun k ↦ t k + ((A k).1 i : WithTop ℝ)) ≤ (p.1 i : WithTop ℝ)) ∧
        (∀ j, (p.2 j : WithTop ℝ) ≤ kpSumTop α (fun k ↦ t k + ((A k).2 j : WithTop ℝ))) := by
  constructor
  · rintro ⟨hp1, hp2, s, hs0, hs1, hle, hge⟩
    obtain ⟨t, htne, htexp⟩ := exists_withTop_weights hα.ne hs0 (exists_pos_of_sum_eq_one hs0 hs1)
    refine ⟨hp1, hp2, t, (kpSumTop_eq_zero_iff hα.ne t).mpr (by simpa [htexp] using hs1),
      fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [kpSumTop_shift_eq_of_exists α htne]; simp_rw [htexp]
      exact WithTop.coe_le_coe.mpr (hle i)
    · rw [kpSumTop_shift_eq_of_exists α htne]; simp_rw [htexp]
      exact WithTop.coe_le_coe.mpr (hge j)
  · rintro ⟨hp1, hp2, t, ht0, hle, hge⟩
    have hs1 : ∑ k, expTopAlpha α (t k) = 1 := (kpSumTop_eq_zero_iff hα.ne t).mp ht0
    have hs0 : ∀ k, 0 ≤ expTopAlpha α (t k) := fun k ↦ expTopAlpha_nonneg α (t k)
    obtain ⟨k₀, hk₀⟩ := exists_pos_of_sum_eq_one hs0 hs1
    have htne : ∃ k, t k ≠ ⊤ := ⟨k₀, fun h ↦ by simp [h] at hk₀⟩
    refine ⟨hp1, hp2, fun k ↦ expTopAlpha α (t k), hs0, hs1, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := hle i; rw [kpSumTop_shift_eq_of_exists α htne] at hi
      exact WithTop.coe_le_coe.mp hi
    · have hj := hge j; rw [kpSumTop_shift_eq_of_exists α htne] at hj
      exact WithTop.coe_le_coe.mp hj

/-- Hull-plus-cone representation $T_{\mathbb{Q}_\alpha, V}(A) =
(Co^{\sigma_\alpha}(A) + K) \cap \mathbb{R}_+^{m+n}$. -/
theorem quantizedVRSTech_eq_sigmaConvexHull_add_cone {l m n : ℕ} (α : ℝ)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    quantizedVRSTech α A =
      (sigmaProdConvexHull α A + freeDisposalCone m n) ∩
        (nonnegOrthant m ×ˢ nonnegOrthant n) := by
  ext ⟨x, y⟩
  dsimp only [mem_quantizedVRSTech_iff, sigmaProdConvexHull]
  simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_add, mem_freeDisposalCone_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hy, s, hs0, hs1, hle, hge⟩
    let q1 : Fin m → ℝ := fun i ↦ (1 / α) * Real.log (∑ k, s k * Real.exp (α * (A k).1 i))
    let q2 : Fin n → ℝ := fun j ↦ (1 / α) * Real.log (∑ k, s k * Real.exp (α * (A k).2 j))
    refine ⟨⟨(q1, q2), ⟨s, hs0, hs1, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      (x - q1, y - q2), ⟨fun i ↦ sub_nonneg.mpr (hle i), fun j ↦ sub_nonpos.mpr (hge j)⟩,
      by ext i <;> simp⟩, ⟨hx, hy⟩⟩
  · rintro ⟨⟨⟨q1, q2⟩, ⟨s, hs0, hs1, hq1, hq2⟩, ⟨k1, k2⟩, ⟨hk1, hk2⟩, heq⟩, hx, hy⟩
    refine ⟨hx, hy, s, hs0, hs1, fun i ↦ ?_, fun j ↦ ?_⟩
    · have h1 := congr_fun (congrArg Prod.fst heq) i; simp only [Prod.fst_add, Pi.add_apply] at h1
      linarith [hq1 i, hk1 i]
    · have h2 := congr_fun (congrArg Prod.snd heq) j; simp only [Prod.snd_add, Pi.add_apply] at h2
      linarith [hq2 j, hk2 j]

/-- Hull-plus-cone representation $T_{\mathbb{Q}_\alpha, C}(A) =
(Cc^{\sigma_\alpha}(A) + K) \cap \mathbb{R}_+^{m+n}$. -/
theorem quantizedCRSTech_eq_canonicalHull_add_cone {l m n : ℕ} (α : ℝ)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    quantizedCRSTech α A =
      (quantizedProdCanonicalHull α A + freeDisposalCone m n) ∩
        (nonnegOrthant m ×ˢ nonnegOrthant n) := by
  ext ⟨x, y⟩
  dsimp only [mem_quantizedCRSTech_iff, quantizedProdCanonicalHull]
  simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_add, mem_freeDisposalCone_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hy, s, hs0, hspos, hle, hge⟩
    let q1 : Fin m → ℝ := fun i ↦ (1 / α) * Real.log (∑ k, s k * Real.exp (α * (A k).1 i))
    let q2 : Fin n → ℝ := fun j ↦ (1 / α) * Real.log (∑ k, s k * Real.exp (α * (A k).2 j))
    refine ⟨⟨(q1, q2), ⟨s, hs0, hspos, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      (x - q1, y - q2), ⟨fun i ↦ sub_nonneg.mpr (hle i), fun j ↦ sub_nonpos.mpr (hge j)⟩,
      by ext i <;> simp⟩, ⟨hx, hy⟩⟩
  · rintro ⟨⟨⟨q1, q2⟩, ⟨s, hs0, hspos, hq1, hq2⟩, ⟨k1, k2⟩, ⟨hk1, hk2⟩, heq⟩, hx, hy⟩
    refine ⟨hx, hy, s, hs0, hspos, fun i ↦ ?_, fun j ↦ ?_⟩
    · have h1 := congr_fun (congrArg Prod.fst heq) i; simp only [Prod.fst_add, Pi.add_apply] at h1
      linarith [hq1 i, hk1 i]
    · have h2 := congr_fun (congrArg Prod.snd heq) j; simp only [Prod.snd_add, Pi.add_apply] at h2
      linarith [hq2 j, hk2 j]

private lemma isStronglyDisposable_add_cone_inter_local {m n : ℕ}
    (C : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    IsStronglyDisposable ((C + freeDisposalCone m n) ∩
      (nonnegOrthant m ×ˢ nonnegOrthant n)) := by
  rw [isStronglyDisposable_iff_add]; ext z; simp only [Set.mem_inter_iff, Set.mem_add]
  constructor
  · rintro ⟨⟨q, hq, k, hk, rfl⟩, hz⟩
    exact ⟨⟨q + k, ⟨⟨q, hq, k, hk, rfl⟩, hz⟩, 0, zero_mem_freeDisposalCone m n, add_zero _⟩, hz⟩
  · rintro ⟨⟨_, ⟨⟨q, hq, k₁, hk₁, rfl⟩, _⟩, k₂, hk₂, rfl⟩, hz⟩
    exact ⟨⟨q, hq, k₁ + k₂, add_mem_freeDisposalCone hk₁ hk₂, by abel⟩, hz⟩

/-- $T_{\mathbb{Q}_\alpha, V}(A)$ satisfies free disposability (T3). -/
theorem isStronglyDisposable_quantizedVRSTech {l m n : ℕ} (α : ℝ)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsStronglyDisposable (quantizedVRSTech α A) := by
  rw [quantizedVRSTech_eq_sigmaConvexHull_add_cone]
  exact isStronglyDisposable_add_cone_inter_local _

/-- $T_{\mathbb{Q}_\alpha, C}(A)$ satisfies free disposability (T3). -/
theorem isStronglyDisposable_quantizedCRSTech {l m n : ℕ} (α : ℝ)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsStronglyDisposable (quantizedCRSTech α A) := by
  rw [quantizedCRSTech_eq_canonicalHull_add_cone]
  exact isStronglyDisposable_add_cone_inter_local _

end QuantizedModelsFoundation

end Papers.arxiv_2408_08130
