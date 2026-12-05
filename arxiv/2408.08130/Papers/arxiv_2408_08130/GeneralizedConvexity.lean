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

public import PaperLib.Topology.Hyperspace.CompactLimits
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Tropical.BigOperators
import Mathlib.Algebra.Tropical.Lattice
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Sequences

/-!
# Generalized Convexity, Kolm-Pollack Dequantization, and Tropical Limit Sets

Formalization of Section 3 (§3.1–§3.3) of Briec, Mussard, and Ravelojaona (arXiv:2408.08130)
in Lean under standard Lean axioms: power-mean convexities (`powerIso`, `phiMap`, `IsPhiConvex`,
`phiConvexHull`, `phiNegConvexHull`), $\mathbb{B}$- and inverse $\mathbb{B}$-convexity
(`IsBConvex`, `IsInvBConvex`, `bConvexHull`, `invBConvexHull`), Painlevé-Kuratowski limits
(`IsKuratowskiLimit`, Briec-Horvath and Adilov-Yesilce theorems), the Kolm-Pollack form
(`kpAdd`, `kpAddBot`, `kpAddTop`, `varsigma`, `sigmaMap`, `IsPsiConvex`, `sigmaConvexHull`),
and tropical limits (`maxPlusConvexHull`, `minPlusConvexHull`, `IsMaxPlusConvex`,
`IsMinPlusConvex`, `MaxTropical (WithBot ℝ)`, `MinTropical (WithTop ℝ)`).
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2408_08130

/-! ### Part 1: Shared Helpers -/

section Helpers

private lemma mem_convexHull_image_range_iff_fin {E F : Type*} [AddCommGroup F] [Module ℝ F]
    {l : ℕ} (g : E → F) (A : Fin l → E) {y : F} : y ∈ convexHull ℝ (g '' Set.range A) ↔
      ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (∑ k, s k = 1) ∧ ∑ k, s k • g (A k) = y := by
  classical
  rw [← Set.range_comp]; refine ⟨fun hy ↦ ?_, fun ⟨s, hs0, hs1, hsy⟩ ↦
    hsy ▸ mem_convexHull_of_exists_fintype s (fun k ↦ g (A k)) hs0 hs1 (fun k ↦ ⟨k, rfl⟩) rfl⟩
  obtain ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hy
  choose idx hidx using hz
  refine ⟨fun k ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = k), w i,
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hw0 _,
    (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) w).trans hw1, ?_⟩
  calc ∑ k : Fin l, (∑ i ∈ Finset.univ.filter (fun i ↦ idx i = k), w i) • g (A k)
      = ∑ k : Fin l, ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = k), w i • g (A (idx i)) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    _ = ∑ i : ι, w i • z i := (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _)
          |>.trans (Finset.sum_congr rfl fun i _ ↦ by
            have hi := hidx i; dsimp only [Function.comp_def] at hi; rw [hi])
private lemma sum_mul_pos_of_simplex {l : ℕ} {s f : Fin l → ℝ} (hs0 : ∀ k, 0 ≤ s k)
    (hs1 : ∑ k, s k = 1) (hf : ∀ k, 0 < f k) : 0 < ∑ k, s k * f k := by
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, 0 < s k₀ := by
    by_contra hn; push Not at hn
    linarith [Finset.sum_eq_zero fun k (_ : k ∈ Finset.univ) ↦ le_antisymm (hn k) (hs0 k)]
  exact lt_of_lt_of_le (mul_pos hk₀ (hf k₀))
    (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hs0 k) (hf k).le) (Finset.mem_univ k₀))
private lemma tendsto_iSup_fin_succ :
    ∀ {n : ℕ} {f : ℕ → Fin (n + 1) → ℝ} {g : Fin (n + 1) → ℝ},
      (∀ k, Tendsto (fun m ↦ f m k) atTop (𝓝 (g k))) →
      Tendsto (fun m ↦ ⨆ k, f m k) atTop (𝓝 (⨆ k, g k))
  | 0, _, _, hf => by simpa [ciSup_unique] using hf 0
  | n + 1, f, g, hf => by
    have hrew : ∀ h : Fin (n + 2) → ℝ, (⨆ k, h k) = max (h 0) (⨆ k : Fin (n + 1), h k.succ) :=
      fun h ↦ le_antisymm (ciSup_le (Fin.cases (le_max_left _ _) fun k ↦ (le_ciSup
        (Set.finite_range fun j : Fin (n + 1) ↦ h j.succ).bddAbove k).trans (le_max_right _ _)))
        (max_le (le_ciSup (Set.finite_range h).bddAbove 0)
          (ciSup_le fun k ↦ le_ciSup (Set.finite_range h).bddAbove k.succ))
    simp_rw [hrew]; exact (hf 0).max (tendsto_iSup_fin_succ fun k ↦ hf k.succ)
private lemma tendsto_iSup_of_finite {ι : Type*} [Finite ι] [Nonempty ι]
    {f : ℕ → ι → ℝ} {g : ι → ℝ} (hf : ∀ k, Tendsto (fun m ↦ f m k) atTop (𝓝 (g k))) :
    Tendsto (fun m ↦ ⨆ k, f m k) atTop (𝓝 (⨆ k, g k)) := by
  have := Fintype.ofFinite ι
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  let e : Fin (n + 1) ≃ ι := (finCongr hn.symm).trans (Fintype.equivFin ι).symm
  simp_rw [show ∀ h : ι → ℝ, (⨆ k, h k) = ⨆ j : Fin (n + 1), h (e j) from fun _ ↦ e.iSup_comp.symm]
  exact tendsto_iSup_fin_succ fun j ↦ hf (e j)
private lemma continuous_iSup_of_finite {ι : Type*} [Finite ι] [Nonempty ι] :
    Continuous (fun f : ι → ℝ ↦ ⨆ k, f k) := continuous_iff_seqContinuous.mpr fun _ _ hx ↦
  tendsto_iSup_of_finite fun k ↦ (continuous_apply k).continuousAt.tendsto.comp hx
private lemma tendsto_rpow_one_div_atTop {c : ℝ} (hc : 0 < c) {α : ℕ → ℝ}
    (hα : Tendsto α atTop atTop) : Tendsto (fun n ↦ c ^ (1 / α n)) atTop (𝓝 1) := by
  simpa only [Function.comp_def, Real.rpow_zero] using (Real.continuousAt_const_rpow
    hc.ne').tendsto.comp ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hα)
private lemma tendsto_rpow_sum_eq_iSup {l : ℕ} (hl : 0 < l) {β : ℕ → ℝ}
    (hβ : Tendsto β atTop atTop) {w : ℕ → Fin l → ℝ} {g : Fin l → ℝ}
    (hw0 : ∀ᶠ m in atTop, ∀ k, 0 ≤ w m k) (hw : ∀ k, Tendsto (fun m ↦ w m k) atTop (𝓝 (g k))) :
    Tendsto (fun m ↦ (∑ k, (w m k) ^ (β m)) ^ (1 / β m)) atTop (𝓝 (⨆ k, g k)) := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  let M : ℕ → ℝ := fun m ↦ ⨆ k, w m k
  have hM : Tendsto M atTop (𝓝 (⨆ k, g k)) := tendsto_iSup_of_finite hw
  have hbounds : ∀ᶠ m in atTop, M m ≤ (∑ k, (w m k) ^ (β m)) ^ (1 / β m) ∧
      (∑ k, (w m k) ^ (β m)) ^ (1 / β m) ≤ (l : ℝ) ^ (1 / β m) * M m := by
    filter_upwards [hβ.eventually_gt_atTop 0, hw0] with m hm hwm
    have hM0 : 0 ≤ M m := le_ciSup_of_le (Set.finite_range (w m)).bddAbove ⟨0, hl⟩ (hwm _)
    obtain ⟨k₁, hk₁⟩ := exists_eq_ciSup_of_finite (f := w m)
    have hlo := Real.rpow_le_rpow (Real.rpow_nonneg hM0 _) (show (M m) ^ (β m) ≤ ∑ k,
      (w m k) ^ (β m) by dsimp only [M]; rw [← hk₁]; exact Finset.single_le_sum (fun k _ ↦
        Real.rpow_nonneg (hwm k) _) (Finset.mem_univ k₁)) (one_div_pos.mpr hm).le
    have hhigh : ∑ k, (w m k) ^ (β m) ≤ (l : ℝ) * (M m) ^ (β m) := (Finset.sum_le_sum fun k _ ↦
      Real.rpow_le_rpow (hwm k) (show w m k ≤ M m from
        le_ciSup (Set.finite_range (w m)).bddAbove k) hm.le).trans (by simp)
    have hhi := Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hwm k) _)
      hhigh (one_div_pos.mpr hm).le
    rw [← Real.rpow_mul hM0, mul_one_div_cancel hm.ne', Real.rpow_one] at hlo
    rw [Real.mul_rpow hl_pos.le (Real.rpow_nonneg hM0 _), ← Real.rpow_mul hM0,
      mul_one_div_cancel hm.ne', Real.rpow_one] at hhi
    exact ⟨hlo, hhi⟩
  have hupper : Tendsto (fun m ↦ (l : ℝ) ^ (1 / β m) * M m) atTop (𝓝 (⨆ k, g k)) := by
    simpa using (tendsto_rpow_one_div_atTop hl_pos hβ).mul hM
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hM hupper
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)
private lemma ciSup_mul_nonneg {ι : Type*} [Finite ι] [Nonempty ι] {c : ℝ} (hc : 0 ≤ c)
    (f : ι → ℝ) : (⨆ k, c * f k) = c * ⨆ k, f k :=
  let ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := f)
  le_antisymm (ciSup_le fun k ↦ mul_le_mul_of_nonneg_left
    (le_ciSup (Set.finite_range f).bddAbove k) hc)
    (hk₀ ▸ le_ciSup (Set.finite_range fun k ↦ c * f k).bddAbove k₀)
private lemma ciInf_mul_nonneg {ι : Type*} [Finite ι] [Nonempty ι] {c : ℝ} (hc : 0 ≤ c)
    (f : ι → ℝ) : (⨅ k, c * f k) = c * ⨅ k, f k :=
  let ⟨k₀, hk₀⟩ := exists_eq_ciInf_of_finite (f := f)
  le_antisymm (hk₀ ▸ ciInf_le (Set.finite_range fun k ↦ c * f k).bddBelow k₀)
    (le_ciInf fun k ↦ mul_le_mul_of_nonneg_left (ciInf_le (Set.finite_range f).bddBelow k) hc)
private lemma ciSup_max {ι : Type*} [Finite ι] [Nonempty ι] (f g : ι → ℝ) :
    (⨆ k, max (f k) (g k)) = max (⨆ k, f k) (⨆ k, g k) := le_antisymm (ciSup_le fun k ↦
  max_le_max (le_ciSup (Set.finite_range f).bddAbove k) (le_ciSup (Set.finite_range g).bddAbove k))
  (max_le (ciSup_le fun k ↦ le_ciSup_of_le (Set.finite_range _).bddAbove k (le_max_left _ _))
    (ciSup_le fun k ↦ le_ciSup_of_le (Set.finite_range _).bddAbove k (le_max_right _ _)))
private lemma ciInf_min {ι : Type*} [Finite ι] [Nonempty ι] (f g : ι → ℝ) :
    (⨅ k, min (f k) (g k)) = min (⨅ k, f k) (⨅ k, g k) := le_antisymm (le_min
  (le_ciInf fun k ↦ ciInf_le_of_le (Set.finite_range _).bddBelow k (min_le_left _ _))
  (le_ciInf fun k ↦ ciInf_le_of_le (Set.finite_range _).bddBelow k (min_le_right _ _)))
  (le_ciInf fun k ↦ min_le_min (ciInf_le (Set.finite_range f).bddBelow k)
    (ciInf_le (Set.finite_range g).bddBelow k))

end Helpers

/-! ### Part 2: Power-Mean Isomorphisms and $\phi_\alpha$-Convexity -/

section PowerMean

/-- Signed power isomorphism $\varphi_\alpha(\lambda) = \lambda^\alpha$ ($\lambda \ge 0$),
$-|\lambda|^\alpha$ ($\lambda < 0$). -/
noncomputable def powerIso (α lam : ℝ) : ℝ := if 0 ≤ lam then lam ^ α else -(|lam| ^ α)
lemma powerIso_nonneg {α lam : ℝ} (hlam : 0 ≤ lam) : powerIso α lam = lam ^ α := by
  simp [powerIso, hlam]
lemma powerIso_neg {α lam : ℝ} (hlam : lam < 0) : powerIso α lam = -((-lam) ^ α) := by
  simp [powerIso, not_le.mpr hlam, abs_of_neg hlam]
@[simp] lemma powerIso_zero {α : ℝ} (hα : α ≠ 0) : powerIso α 0 = 0 := by
  simp [powerIso, Real.zero_rpow hα]
@[simp] lemma powerIso_one (α : ℝ) : powerIso α 1 = 1 := by simp [powerIso]
@[simp] lemma powerIso_one_exp (lam : ℝ) : powerIso 1 lam = lam := by
  by_cases h : 0 ≤ lam <;> [simp [powerIso_nonneg h]; simp [powerIso_neg (not_le.mp h)]]
lemma powerIso_nonneg_val {α lam : ℝ} (hlam : 0 ≤ lam) : 0 ≤ powerIso α lam :=
  (powerIso_nonneg hlam).symm ▸ Real.rpow_nonneg hlam α
lemma powerIso_pos_of_pos {α lam : ℝ} (hlam : 0 < lam) : 0 < powerIso α lam :=
  (powerIso_nonneg hlam.le).symm ▸ Real.rpow_pos_of_pos hlam α
lemma powerIso_mul {α : ℝ} (hα : α ≠ 0) (a b : ℝ) :
    powerIso α (a * b) = powerIso α a * powerIso α b := by
  by_cases ha0 : a = 0; · simp [ha0, hα]
  by_cases hb0 : b = 0; · simp [hb0, hα]
  rcases lt_or_gt_of_ne ha0 with ha | ha <;> rcases lt_or_gt_of_ne hb0 with hb | hb
  · rw [powerIso_nonneg (mul_pos_of_neg_of_neg ha hb).le, powerIso_neg ha, powerIso_neg hb,
      neg_mul_neg, ← Real.mul_rpow (neg_pos.mpr ha).le (neg_pos.mpr hb).le]; ring_nf
  · rw [powerIso_neg (mul_neg_of_neg_of_pos ha hb), powerIso_neg ha, powerIso_nonneg hb.le,
      neg_mul, ← Real.mul_rpow (neg_pos.mpr ha).le hb.le]; ring_nf
  · rw [powerIso_neg (mul_neg_of_pos_of_neg ha hb), powerIso_nonneg ha.le, powerIso_neg hb,
      mul_neg, ← Real.mul_rpow ha.le (neg_pos.mpr hb).le]; ring_nf
  · rw [powerIso_nonneg (mul_pos ha hb).le, powerIso_nonneg ha.le, powerIso_nonneg hb.le,
      Real.mul_rpow ha.le hb.le]
lemma powerIso_inv_cancel {α : ℝ} (hα : 0 < α) (lam : ℝ) :
    powerIso (1 / α) (powerIso α lam) = lam := by
  by_cases h : 0 ≤ lam
  · rw [powerIso_nonneg h, powerIso_nonneg (Real.rpow_nonneg h α), ← Real.rpow_mul h,
      mul_one_div_cancel hα.ne', Real.rpow_one]
  · have hlt : lam < 0 := not_le.mp h
    rw [powerIso_neg hlt, powerIso_neg (neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hlt) α)),
      neg_neg, ← Real.rpow_mul (neg_pos.mpr hlt).le, mul_one_div_cancel hα.ne',
      Real.rpow_one, neg_neg]
lemma powerIso_cancel_inv {α : ℝ} (hα : 0 < α) (lam : ℝ) :
    powerIso α (powerIso (1 / α) lam) = lam := by
  simpa [one_div_one_div] using powerIso_inv_cancel (one_div_pos.mpr hα) lam
lemma strictMono_powerIso {α : ℝ} (hα : 0 < α) : StrictMono (powerIso α) := fun a b hab ↦ by
  by_cases ha : 0 ≤ a
  · rw [powerIso_nonneg ha, powerIso_nonneg (ha.trans hab.le)]; exact Real.rpow_lt_rpow ha hab hα
  · by_cases hb : 0 ≤ b
    · have hlt : powerIso α a < 0 := by
        rw [powerIso_neg (not_le.mp ha)]
        exact neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr (not_le.mp ha)) α)
      exact hlt.trans_le (powerIso_nonneg_val hb)
    · rw [powerIso_neg (not_le.mp ha), powerIso_neg (not_le.mp hb), neg_lt_neg_iff]
      exact Real.rpow_lt_rpow (neg_pos.mpr (not_le.mp hb)).le (neg_lt_neg hab) hα
lemma continuous_powerIso {α : ℝ} (hα : 0 < α) : Continuous (powerIso α) := by
  refine Continuous.if (fun lam hlam ↦ ?_) (continuous_id.rpow_const fun _ ↦ Or.inr hα.le)
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hα.le).neg)
  change lam ∈ frontier (Set.Ici (0 : ℝ)) at hlam
  rw [frontier_Ici, Set.mem_singleton_iff] at hlam; subst hlam; simp [Real.zero_rpow hα.ne']

/-- Scalar $\alpha$-addition $\lambda \stackrel{\alpha}{+} \mu$. -/
noncomputable def phiScalarAdd (α lam mu : ℝ) : ℝ :=
  powerIso (1 / α) (powerIso α lam + powerIso α mu)
lemma phiScalarAdd_def (α lam mu : ℝ) :
    phiScalarAdd α lam mu = powerIso (1 / α) (powerIso α lam + powerIso α mu) := rfl

/-- Elementwise power map $\phi_\alpha : \mathbb{R}^d \to \mathbb{R}^d$. -/
noncomputable def phiMap {d : ℕ} (α : ℝ) (x : Fin d → ℝ) : Fin d → ℝ := fun i ↦ powerIso α (x i)
@[simp, grind =] lemma phiMap_apply {d : ℕ} (α : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    phiMap α x i = powerIso α (x i) := rfl
lemma phiMap_inv_cancel {d : ℕ} {α : ℝ} (hα : 0 < α) (x : Fin d → ℝ) :
    phiMap (1 / α) (phiMap α x) = x := by ext i; exact powerIso_inv_cancel hα (x i)
lemma phiMap_cancel_inv {d : ℕ} {α : ℝ} (hα : 0 < α) (x : Fin d → ℝ) :
    phiMap α (phiMap (1 / α) x) = x := by ext i; exact powerIso_cancel_inv hα (x i)
lemma phiMap_smul {d : ℕ} {α : ℝ} (hα : α ≠ 0) (c : ℝ) (x : Fin d → ℝ) :
    phiMap α (c • x) = powerIso α c • phiMap α x := by ext i; exact powerIso_mul hα c (x i)
lemma continuous_phiMap {d : ℕ} {α : ℝ} (hα : 0 < α) : Continuous (phiMap (d := d) α) :=
  continuous_pi fun i ↦ (continuous_powerIso hα).comp (continuous_apply i)
lemma phiMap_injective {d : ℕ} {α : ℝ} (hα : 0 < α) :
    Function.Injective (phiMap (d := d) α) := fun x y h ↦ by
  have := congrArg (phiMap (1 / α)) h; rwa [phiMap_inv_cancel hα x, phiMap_inv_cancel hα y] at this

/-- Vector $\alpha$-addition $x \stackrel{\alpha}{+} y$. -/
noncomputable def phiAdd {d : ℕ} (α : ℝ) (x y : Fin d → ℝ) : Fin d → ℝ :=
  phiMap (1 / α) (phiMap α x + phiMap α y)
lemma phiAdd_def {d : ℕ} (α : ℝ) (x y : Fin d → ℝ) :
    phiAdd α x y = phiMap (1 / α) (phiMap α x + phiMap α y) := rfl

/-- $\phi_\alpha$-convexity: closure under $s x \stackrel{\alpha}{+} t y$ with $s, t \in [0, 1]$
and $s \stackrel{\alpha}{+} t = 1$. -/
def IsPhiConvex {d : ℕ} (α : ℝ) (C : Set (Fin d → ℝ)) : Prop :=
  ∀ ⦃x : Fin d → ℝ⦄, x ∈ C → ∀ ⦃y : Fin d → ℝ⦄, y ∈ C → ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ 1 →
    0 ≤ t → t ≤ 1 → phiScalarAdd α s t = 1 → phiAdd α (s • x) (t • y) ∈ C

/-- For $\alpha > 0$, $C \subseteq \mathbb{R}^d$ is $\phi_\alpha$-convex iff $\phi_\alpha(C)$
is convex. -/
theorem isPhiConvex_iff_convex_image {d : ℕ} {α : ℝ} (hα : 0 < α) (C : Set (Fin d → ℝ)) :
    IsPhiConvex α C ↔ Convex ℝ (phiMap α '' C) := by
  refine ⟨?_, fun hconv x hx y hy s t hs0 _ ht0 _ hadd ↦ ?_⟩
  · rintro hC _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    let s := a ^ (1 / α); let t := b ^ (1 / α)
    have hps : powerIso α s = a := by rw [powerIso_nonneg (Real.rpow_nonneg ha _),
      ← Real.rpow_mul ha, one_div_mul_cancel hα.ne', Real.rpow_one]
    have hpt : powerIso α t = b := by rw [powerIso_nonneg (Real.rpow_nonneg hb _),
      ← Real.rpow_mul hb, one_div_mul_cancel hα.ne', Real.rpow_one]
    refine ⟨phiAdd α (s • x) (t • y), hC hx hy (Real.rpow_nonneg ha _)
      (Real.rpow_le_one ha (by linarith) (one_div_pos.mpr hα).le) (Real.rpow_nonneg hb _)
      (Real.rpow_le_one hb (by linarith) (one_div_pos.mpr hα).le)
      (by simp [phiScalarAdd, hps, hpt, hab]), ?_⟩
    rw [phiAdd, phiMap_cancel_inv hα, phiMap_smul hα.ne', phiMap_smul hα.ne', hps, hpt]
  · have hst : powerIso α s + powerIso α t = 1 := by
      have := congrArg (powerIso α) hadd
      rwa [phiScalarAdd, powerIso_cancel_inv hα, powerIso_one] at this
    obtain ⟨z, hz, hzeq⟩ := hconv ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      (powerIso_nonneg_val hs0) (powerIso_nonneg_val ht0) hst
    rwa [show phiAdd α (s • x) (t • y) = z by
      rw [phiAdd, phiMap_smul hα.ne', phiMap_smul hα.ne', ← hzeq, phiMap_inv_cancel hα]]
theorem isPhiConvex_one_iff_convex {d : ℕ} (C : Set (Fin d → ℝ)) :
    IsPhiConvex 1 C ↔ Convex ℝ C := by
  have himg : phiMap (d := d) 1 '' C = C := by
    ext x; simp [show ∀ y : Fin d → ℝ, phiMap 1 y = y from fun y ↦ by ext i; simp]
  rw [isPhiConvex_iff_convex_image zero_lt_one, himg]

/-- The $\phi_\alpha$-convex hull $Co^{\phi_\alpha}(A)$. -/
def phiConvexHull {l d : ℕ} (α : ℝ) (A : Fin l → Fin d → ℝ) : Set (Fin d → ℝ) :=
  { x | ∃ t : Fin l → ℝ, (∀ k, 0 ≤ t k) ∧ (∑ k, (t k) ^ α = 1) ∧
    ∀ i, x i = powerIso (1 / α) (∑ k, powerIso α (t k * A k i)) }
theorem phiConvexHull_eq_image_convexHull {l d : ℕ} {α : ℝ} (hα : 0 < α)
    (A : Fin l → Fin d → ℝ) :
    phiConvexHull α A = phiMap (1 / α) '' convexHull ℝ (phiMap α '' Set.range A) := by
  ext x; constructor
  · rintro ⟨t, ht0, ht1, hx⟩
    refine ⟨fun i ↦ ∑ k, (t k) ^ α * powerIso α (A k i),
      (mem_convexHull_image_range_iff_fin (phiMap α) A).mpr ⟨fun k ↦ (t k) ^ α,
        fun k ↦ Real.rpow_nonneg (ht0 k) _, ht1, by ext i; simp [Finset.sum_apply]⟩, ?_⟩
    ext i; rw [phiMap_apply, hx i]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [powerIso_mul hα.ne', powerIso_nonneg (ht0 k)]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, hs0, hs1, rfl⟩ := (mem_convexHull_image_range_iff_fin (phiMap α) A).mp hy
    refine ⟨fun k ↦ (s k) ^ (1 / α), fun k ↦ Real.rpow_nonneg (hs0 k) _,
      (Finset.sum_congr rfl fun k _ ↦ by
        rw [← Real.rpow_mul (hs0 k), one_div_mul_cancel hα.ne', Real.rpow_one]).trans hs1,
      fun i ↦ ?_⟩
    rw [phiMap_apply]; congr 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, phiMap_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [powerIso_mul hα.ne', powerIso_nonneg (Real.rpow_nonneg (hs0 k) _),
        ← Real.rpow_mul (hs0 k), one_div_mul_cancel hα.ne', Real.rpow_one]
theorem phiConvexHull_eq_rpow_of_nonneg {l d : ℕ} (α : ℝ)
    {A : Fin l → Fin d → ℝ} (hA : ∀ k i, 0 ≤ A k i) :
    phiConvexHull α A = { x | ∃ t : Fin l → ℝ, (∀ k, 0 ≤ t k) ∧ (∑ k, (t k) ^ α = 1) ∧
      ∀ i, x i = (∑ k, (t k) ^ α * (A k i) ^ α) ^ (1 / α) } := by
  ext x; refine exists_congr fun t ↦ and_congr_right fun ht0 ↦ and_congr_right fun _ ↦
    forall_congr' fun i ↦ ?_
  rw [Finset.sum_congr rfl (fun k _ ↦ by
    rw [powerIso_nonneg (mul_nonneg (ht0 k) (hA k i)), Real.mul_rpow (ht0 k) (hA k i)]),
    powerIso_nonneg (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Real.rpow_nonneg (ht0 k) _) (Real.rpow_nonneg (hA k i) _))]
theorem subset_phiConvexHull {l d : ℕ} {α : ℝ} (hα : 0 < α) (A : Fin l → Fin d → ℝ) :
    Set.range A ⊆ phiConvexHull α A := by
  rw [phiConvexHull_eq_image_convexHull hα]; rintro _ ⟨k, rfl⟩
  exact ⟨phiMap α (A k), subset_convexHull ℝ _ ⟨A k, ⟨k, rfl⟩, rfl⟩, phiMap_inv_cancel hα _⟩
theorem isPhiConvex_phiConvexHull {l d : ℕ} {α : ℝ} (hα : 0 < α) (A : Fin l → Fin d → ℝ) :
    IsPhiConvex α (phiConvexHull α A) := by
  rw [isPhiConvex_iff_convex_image hα, phiConvexHull_eq_image_convexHull hα]
  have himg : phiMap α '' (phiMap (1 / α) '' convexHull ℝ (phiMap α '' Set.range A)) =
      convexHull ℝ (phiMap α '' Set.range A) := by
    ext z; simp only [Set.mem_image, exists_exists_and_eq_and, phiMap_cancel_inv hα,
      exists_eq_right]
  rw [himg]; exact convex_convexHull ℝ _
theorem isCompact_phiConvexHull {l d : ℕ} {α : ℝ} (hα : 0 < α) (A : Fin l → Fin d → ℝ) :
    IsCompact (phiConvexHull α A) := by
  rw [phiConvexHull_eq_image_convexHull hα]
  exact ((Set.finite_range A).image _ |>.isCompact_convexHull ℝ).image
    (continuous_phiMap (one_div_pos.mpr hα))

/-- The negative-power convex hull $Co^\alpha(A)$ ($\alpha < 0$) for positive data $A_{k,i} > 0$.
-/
def phiNegConvexHull {l d : ℕ} (α : ℝ) (A : Fin l → Fin d → ℝ) : Set (Fin d → ℝ) :=
  { x | ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (∑ k, s k = 1) ∧
    ∀ i, x i = (∑ k, s k * (A k i) ^ α) ^ (1 / α) }

/-- Extended negative-power map $\varphi_\alpha : \mathbb{R}_{++} \cup \{+\infty\} \to \mathbb{R}$
with $\varphi_\alpha(+\infty) = 0$. -/
noncomputable def rpowTop (α : ℝ) : WithTop ℝ → ℝ | ⊤ => 0 | (r : ℝ) => r ^ α
@[simp] private lemma rpowTop_top (α : ℝ) : rpowTop α ⊤ = 0 := rfl
@[simp] private lemma rpowTop_coe (α r : ℝ) : rpowTop α (r : WithTop ℝ) = r ^ α := rfl
theorem mem_phiNegConvexHull_iff_exists_withTop {l d : ℕ} {α : ℝ} (hα : α < 0)
    {A : Fin l → Fin d → ℝ} {x : Fin d → ℝ} :
    x ∈ phiNegConvexHull α A ↔
      ∃ t : Fin l → WithTop ℝ, (∀ k, 0 < t k) ∧ (∑ k, rpowTop α (t k) = 1) ∧
        ∀ i, x i = (∑ k, rpowTop α (t k) * (A k i) ^ α) ^ (1 / α) := by
  classical
  refine ⟨fun ⟨s, hs0, hs1, hx⟩ ↦ ?_, fun ⟨t, ht0, ht1, hx⟩ ↦ ⟨fun k ↦ rpowTop α (t k), fun k ↦ by
    have htk := ht0 k; dsimp only; cases hk : t k with
    | top => simp [rpowTop]
    | coe r => rw [hk] at htk; exact Real.rpow_nonneg (WithTop.coe_pos.mp htk).le _, ht1, hx⟩⟩
  have hterm : ∀ k, rpowTop α (if s k = 0 then ⊤ else ((s k) ^ (1 / α) : ℝ)) = s k := fun k ↦ by
    split_ifs with hk
    · simp [hk]
    · rw [rpowTop_coe, ← Real.rpow_mul (lt_of_le_of_ne (hs0 k) (Ne.symm hk)).le,
        one_div_mul_cancel hα.ne, Real.rpow_one]
  refine ⟨fun k ↦ if s k = 0 then ⊤ else ((s k) ^ (1 / α) : ℝ), fun k ↦ ?_,
    by simp_rw [hterm, hs1], fun i ↦ by simp_rw [hterm]; exact hx i⟩
  dsimp only; split_ifs with hk
  · exact WithTop.coe_lt_top 0
  · exact WithTop.coe_pos.mpr (Real.rpow_pos_of_pos (lt_of_le_of_ne (hs0 k) (Ne.symm hk)) _)

theorem phiNegConvexHull_eq_image_convexHull {l d : ℕ} (α : ℝ)
    {A : Fin l → Fin d → ℝ} (hA : ∀ k i, 0 < A k i) :
    phiNegConvexHull α A = phiMap (1 / α) '' convexHull ℝ (phiMap α '' Set.range A) := by
  have hsum_eq : ∀ (s : Fin l → ℝ) i, (∑ k, s k • phiMap α (A k)) i = ∑ k, s k * (A k i) ^ α :=
    fun s i ↦ by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, phiMap_apply]; exact
      Finset.sum_congr rfl fun k _ ↦ by rw [powerIso_nonneg (hA k i).le]
  ext x; constructor
  · rintro ⟨s, hs0, hs1, hx⟩
    refine ⟨fun i ↦ ∑ k, s k * (A k i) ^ α, (mem_convexHull_image_range_iff_fin (phiMap α) A).mpr
      ⟨s, hs0, hs1, funext fun i ↦ hsum_eq s i⟩, funext fun i ↦ ?_⟩
    rw [phiMap_apply, hx i]
    exact powerIso_nonneg
      (sum_mul_pos_of_simplex hs0 hs1 fun k ↦ Real.rpow_pos_of_pos (hA k i) α).le
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, hs0, hs1, rfl⟩ := (mem_convexHull_image_range_iff_fin (phiMap α) A).mp hy
    refine ⟨s, hs0, hs1, fun i ↦ ?_⟩
    rw [phiMap_apply, hsum_eq s i, powerIso_nonneg
      (sum_mul_pos_of_simplex hs0 hs1 fun k ↦ Real.rpow_pos_of_pos (hA k i) α).le]
theorem subset_phiNegConvexHull {l d : ℕ} {α : ℝ} (hα : α ≠ 0) {A : Fin l → Fin d → ℝ}
    (hA : ∀ k i, 0 < A k i) : Set.range A ⊆ phiNegConvexHull α A := by
  classical
  rintro _ ⟨k₀, rfl⟩
  refine ⟨fun k ↦ if k = k₀ then 1 else 0, fun k ↦ by dsimp only; split_ifs <;> norm_num,
    by simp, fun i ↦ ?_⟩
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Real.rpow_mul (hA k₀ i).le, mul_one_div_cancel hα, Real.rpow_one]
theorem isCompact_phiNegConvexHull {l d : ℕ} (α : ℝ) {A : Fin l → Fin d → ℝ}
    (hA : ∀ k i, 0 < A k i) : IsCompact (phiNegConvexHull α A) := by
  rw [phiNegConvexHull_eq_image_convexHull α hA]
  have hsub : convexHull ℝ (phiMap α '' Set.range A) ⊆ {y : Fin d → ℝ | ∀ i, 0 < y i} := by
    intro y hy i
    obtain ⟨s, hs0, hs1, rfl⟩ := (mem_convexHull_image_range_iff_fin (phiMap α) A).mp hy
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, phiMap_apply]
    exact sum_mul_pos_of_simplex hs0 hs1 fun k ↦ powerIso_pos_of_pos (hA k i)
  have hcont : ContinuousOn (phiMap (d := d) (1 / α)) {y : Fin d → ℝ | ∀ i, 0 < y i} :=
    continuousOn_pi.mpr fun i ↦ ((continuous_apply i).continuousOn.rpow_const
      fun y hy ↦ Or.inl (hy i).ne').congr fun y hy ↦ by rw [phiMap_apply, powerIso_nonneg (hy i).le]
  exact (((Set.finite_range A).image _).isCompact_convexHull ℝ).image_of_continuousOn
    (hcont.mono hsub)

/-- Closure of the strictly-positive-weight negative-power hull equals `phiNegConvexHull`. -/
theorem closure_strictPos_phiNegConvexHull_eq {l d : ℕ} {α : ℝ} (hα : α ≠ 0)
    {A : Fin l → Fin d → ℝ} (hA : ∀ k i, 0 < A k i) :
    closure { x | ∃ t : Fin l → ℝ, (∀ k, 0 < t k) ∧ (∑ k, (t k) ^ α = 1) ∧
      ∀ i, x i = (∑ k, (t k) ^ α * (A k i) ^ α) ^ (1 / α) } = phiNegConvexHull α A := by
  refine subset_antisymm (closure_minimal (fun x ⟨t, ht0, ht1, hxi⟩ ↦
    ⟨fun k ↦ (t k) ^ α, fun k ↦ Real.rpow_nonneg (ht0 k).le _, ht1, hxi⟩)
    (isCompact_phiNegConvexHull α hA).isClosed) ?_
  rintro x ⟨s, hs0, hs1, hxi⟩
  let dn : ℕ → ℝ := fun n ↦ 1 + (l : ℝ) / ((n + 1 : ℕ) : ℝ)
  let w : ℕ → Fin l → ℝ := fun n k ↦ (s k + 1 / ((n + 1 : ℕ) : ℝ)) / dn n
  have hdn_pos : ∀ n, 0 < dn n := fun n ↦
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (Nat.cast_nonneg l) (Nat.cast_nonneg _))
  have hw_pos : ∀ n k, 0 < w n k := fun n k ↦ div_pos (add_pos_of_nonneg_of_pos (hs0 k)
    (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))) (hdn_pos n)
  have hw_sum : ∀ n, ∑ k, w n k = 1 := fun n ↦ by
    simp only [w, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hs1, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact mul_inv_cancel₀ (hdn_pos n).ne'
  have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hw_lim : ∀ k, Tendsto (fun n ↦ w n k) atTop (𝓝 (s k)) := fun k ↦ by
    simpa only [w, add_zero, div_one] using show Tendsto (fun n ↦ (s k + 1 / ((n + 1 : ℕ) : ℝ)) /
      dn n) atTop (𝓝 ((s k + 0) / (1 + 0))) from
      ((tendsto_const_nhds (x := s k)).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnat)).div
        (tendsto_const_nhds.add ((tendsto_const_nhds (x := (l : ℝ))).div_atTop hnat)) (by norm_num)
  have hu_lim : Tendsto (fun n i ↦ (∑ k, w n k * (A k i) ^ α) ^ (1 / α)) atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun i ↦ by
      have hsum : ∀ t : Finset (Fin l), Tendsto (fun n ↦ ∑ k ∈ t, w n k * (A k i) ^ α) atTop
          (𝓝 (∑ k ∈ t, s k * (A k i) ^ α)) := fun t ↦ Finset.induction_on t (by simp)
        fun k t hkt ih ↦ by simpa [Finset.sum_insert hkt] using ((hw_lim k).mul_const _).add ih
      rw [hxi i]; exact (hsum Finset.univ).rpow_const
        (Or.inl (sum_mul_pos_of_simplex hs0 hs1 fun k ↦ Real.rpow_pos_of_pos (hA k i) α).ne')
  refine mem_closure_of_tendsto hu_lim (Eventually.of_forall fun n ↦
    ⟨fun k ↦ (w n k) ^ (1 / α), fun k ↦ Real.rpow_pos_of_pos (hw_pos n k) _,
      (Finset.sum_congr rfl fun k _ ↦ by rw [← Real.rpow_mul (hw_pos n k).le,
        one_div_mul_cancel hα, Real.rpow_one]).trans (hw_sum n), fun i ↦ ?_⟩)
  dsimp only; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← Real.rpow_mul (hw_pos n k).le, one_div_mul_cancel hα, Real.rpow_one]

end PowerMean

/-! ### Part 3: $\mathbb{B}$-Convexity, Inverse $\mathbb{B}$-Convexity, and Kuratowski Limits -/

section BConvexity

/-- The $\mathbb{B}$-convex hull $\mathbb{B}(A)$. -/
def bConvexHull {l d : ℕ} (A : Fin l → Fin d → ℝ) : Set (Fin d → ℝ) :=
  { x | ∃ t : Fin l → ℝ, (∀ k, 0 ≤ t k) ∧ (⨆ k, t k = 1) ∧ ∀ i, x i = ⨆ k, t k * A k i }
lemma mem_bConvexHull_iff_exists_eq_one {l d : ℕ} (hl : 0 < l) (A : Fin l → Fin d → ℝ)
    {x : Fin d → ℝ} : x ∈ bConvexHull A ↔ ∃ t : Fin l → ℝ, (∀ k, 0 ≤ t k ∧ t k ≤ 1) ∧
      (∃ k, t k = 1) ∧ ∀ i, x i = ⨆ k, t k * A k i := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  refine ⟨fun ⟨t, ht0, ht1, hx⟩ ↦ let ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := t); ⟨t,
    fun k ↦ ⟨ht0 k, ht1 ▸ le_ciSup (Set.finite_range t).bddAbove k⟩, ⟨k₀, hk₀.trans ht1⟩, hx⟩,
    fun ⟨t, ht01, ⟨k₀, hk₀⟩, hx⟩ ↦ ⟨t, fun k ↦ (ht01 k).1, le_antisymm
      (ciSup_le fun k ↦ (ht01 k).2) (hk₀ ▸ le_ciSup (Set.finite_range t).bddAbove k₀), hx⟩⟩
lemma subset_bConvexHull {l d : ℕ} (hl : 0 < l) {A : Fin l → Fin d → ℝ} (hA : ∀ k i, 0 ≤ A k i) :
    Set.range A ⊆ bConvexHull A := by
  classical
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  rintro _ ⟨k₀, rfl⟩
  refine (mem_bConvexHull_iff_exists_eq_one hl A).mpr ⟨fun k ↦ if k = k₀ then 1 else 0,
    fun k ↦ by dsimp only; split_ifs <;> norm_num, ⟨k₀, by simp⟩, fun i ↦ le_antisymm ?_ ?_⟩
  · simpa using le_ciSup
      (Set.finite_range fun k ↦ (if k = k₀ then (1 : ℝ) else 0) * A k i).bddAbove k₀
  · refine ciSup_le fun k ↦ ?_; dsimp only; split_ifs with hk
    · subst hk; simp
    · simp [hA k₀ i]

/-- The inverse $\mathbb{B}$-convex hull $\mathbb{B}^{-1}(A)$. -/
def invBConvexHull {l d : ℕ} (A : Fin l → Fin d → ℝ) : Set (Fin d → ℝ) :=
  { x | ∃ s : Fin l → ℝ, (∀ k, 1 ≤ s k) ∧ (∃ k, s k = 1) ∧ ∀ i, x i = ⨅ k, s k * A k i }
lemma mem_invBConvexHull_iff_iInf {l d : ℕ} (hl : 0 < l) (A : Fin l → Fin d → ℝ) {x : Fin d → ℝ} :
    x ∈ invBConvexHull A ↔ ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (⨅ k, s k = 1) ∧
      ∀ i, x i = ⨅ k, s k * A k i := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  refine ⟨fun ⟨s, hs1, ⟨k₀, hk₀⟩, hx⟩ ↦ ⟨s, fun k ↦ zero_le_one.trans (hs1 k),
    le_antisymm (hk₀ ▸ ciInf_le (Set.finite_range s).bddBelow k₀) (le_ciInf hs1), hx⟩,
    fun ⟨s, _, hs1, hx⟩ ↦ let ⟨k₀, hk₀⟩ := exists_eq_ciInf_of_finite (f := s); ⟨s, fun k ↦
      hs1 ▸ ciInf_le (Set.finite_range s).bddBelow k, ⟨k₀, hk₀.trans hs1⟩, hx⟩⟩

/-- Extended-real multiplication on `WithTop ℝ` by positive reals. -/
noncomputable def mulTopReal (s : WithTop ℝ) (a : ℝ) : WithTop ℝ :=
  match s with | ⊤ => ⊤ | (r : ℝ) => ((r * a : ℝ) : WithTop ℝ)
@[simp] private lemma mulTopReal_top (a : ℝ) : mulTopReal ⊤ a = ⊤ := rfl
@[simp] private lemma mulTopReal_coe (r a : ℝ) :
    mulTopReal (r : WithTop ℝ) a = ((r * a : ℝ) : WithTop ℝ) := rfl
private lemma coe_ciInf_fin {l : ℕ} (hl : 0 < l) (f : Fin l → ℝ) :
    ((⨅ k, f k : ℝ) : WithTop ℝ) = ⨅ k, (f k : WithTop ℝ) := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  obtain ⟨k₀, hk₀⟩ := exists_eq_ciInf_of_finite (f := f)
  exact le_antisymm (le_ciInf fun k ↦ WithTop.coe_le_coe.mpr
    (ciInf_le (Set.finite_range f).bddBelow k))
    (by simpa [← hk₀] using ciInf_le (Set.finite_range fun k ↦ (f k : WithTop ℝ)).bddBelow k₀)
theorem mem_invBConvexHull_iff_exists_withTop {l d : ℕ} (hl : 0 < l) {A : Fin l → Fin d → ℝ}
    (hA : ∀ k i, 0 < A k i) {x : Fin d → ℝ} :
    x ∈ invBConvexHull A ↔ ∃ s : Fin l → WithTop ℝ, (∀ k, 1 ≤ s k) ∧
      (⨅ k, s k = (1 : WithTop ℝ)) ∧ ∀ i, (x i : WithTop ℝ) = ⨅ k, mulTopReal (s k) (A k i) := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  constructor
  · rintro ⟨s, hs1, ⟨k₀, hk₀⟩, hx⟩
    exact ⟨fun k ↦ (s k : WithTop ℝ), fun k ↦ WithTop.coe_le_coe.mpr (hs1 k), le_antisymm
      (by simpa [hk₀] using ciInf_le (Set.finite_range fun k ↦ (s k : WithTop ℝ)).bddBelow k₀)
      (le_ciInf fun k ↦ WithTop.coe_le_coe.mpr (hs1 k)),
      fun i ↦ hx i ▸ coe_ciInf_fin hl fun k ↦ s k * A k i⟩
  · rintro ⟨s, hs1, hsinf, hx⟩
    obtain ⟨k₀, hk₀⟩ := exists_eq_ciInf_of_finite (f := s)
    have hk₀1 : s k₀ = (1 : WithTop ℝ) := hk₀.trans hsinf
    let M : ℝ := match d with | 0 => 1 | _ + 1 => max 1 (⨆ k, ⨆ i, A k₀ i / A k i)
    have hM1 : 1 ≤ M := by cases d <;> [exact le_rfl; exact le_max_left _ _]
    let s' : Fin l → ℝ := fun k ↦ match s k with | ⊤ => M | (r : ℝ) => r
    have hs'k₀ : s' k₀ = 1 := by simp [s', hk₀1]
    refine ⟨s', fun k ↦ by cases hk : s k using WithTop.recTopCoe with
      | top => simp [s', hk, hM1]
      | coe r => simpa [s', hk] using WithTop.coe_le_coe.mp (hk ▸ hs1 k), ⟨k₀, hs'k₀⟩, fun i ↦ ?_⟩
    have hbound : (x i : WithTop ℝ) ≤ (A k₀ i : WithTop ℝ) := by
      have h1 := ciInf_le (Set.finite_range fun k ↦ mulTopReal (s k) (A k i)).bddBelow k₀
      rwa [← hx i, hk₀1, ← WithTop.coe_one, mulTopReal_coe, one_mul] at h1
    have hle_M : ∀ k, A k₀ i ≤ M * A k i := fun k ↦ by
      obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
      have hM_def : M = max 1 (⨆ j, ⨆ i', A k₀ i' / A j i') := by cases d <;> [contradiction; rfl]
      exact (div_le_iff₀ (hA k i)).mp (hM_def ▸ le_max_of_le_right
        ((le_ciSup (Set.finite_range fun i' ↦ A k₀ i' / A k i').bddAbove i).trans
          (le_ciSup (Set.finite_range fun j ↦ ⨆ i', A k₀ i' / A j i').bddAbove k)))
    have hco : (⨅ k, ((s' k * A k i : ℝ) : WithTop ℝ)) = (x i : WithTop ℝ) := by
      refine le_antisymm ?_ (le_ciInf fun k ↦ ?_)
      · rw [hx i]; refine le_ciInf fun k ↦ ?_
        cases hk : s k using WithTop.recTopCoe with
        | top => exact (ciInf_le (Set.finite_range
            (fun j ↦ ((s' j * A j i : ℝ) : WithTop ℝ))).bddBelow k₀).trans (by simp [hs'k₀])
        | coe r => simpa [s', hk] using ciInf_le (Set.finite_range
            (fun j ↦ ((s' j * A j i : ℝ) : WithTop ℝ))).bddBelow k
      · cases hk : s k using WithTop.recTopCoe with
        | top =>
          have hsk : s' k = M := by simp [s', hk]
          rw [hsk]; exact hbound.trans (WithTop.coe_le_coe.mpr (hle_M k))
        | coe r =>
          have hsk : s' k = r := by simp [s', hk]
          rw [hsk, hx i]; simpa [hk] using
            ciInf_le (Set.finite_range fun j ↦ mulTopReal (s j) (A j i)).bddBelow k
    exact WithTop.coe_inj.mp (hco ▸ (coe_ciInf_fin hl fun k ↦ s' k * A k i)).symm
theorem subset_invBConvexHull {l d : ℕ} (hl : 0 < l) {A : Fin l → Fin d → ℝ}
    (hA : ∀ k i, 0 < A k i) : Set.range A ⊆ invBConvexHull A := by
  classical
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  rintro _ ⟨k₀, rfl⟩
  refine (mem_invBConvexHull_iff_exists_withTop hl hA).mpr
    ⟨fun k ↦ if k = k₀ then 1 else ⊤, fun k ↦ by dsimp only; split_ifs <;> simp,
      le_antisymm (by simpa using ciInf_le (Set.finite_range
        fun k ↦ if k = k₀ then (1 : WithTop ℝ) else ⊤).bddBelow k₀)
        (le_ciInf fun k ↦ by dsimp only; split_ifs <;> simp), fun i ↦ le_antisymm ?_ ?_⟩
  · refine le_ciInf fun k ↦ ?_; dsimp only; split_ifs with hk
    · subst hk; simp [← WithTop.coe_one]
    · simp
  · simpa [← WithTop.coe_one] using ciInf_le (Set.finite_range
      fun k ↦ mulTopReal (if k = k₀ then 1 else ⊤) (A k i)).bddBelow k₀

/-- $\mathbb{B}$-convexity: closure under $\max(s x, t y)$ for $s, t \ge 0$, $\max(s, t) = 1$. -/
def IsBConvex {d : ℕ} (C : Set (Fin d → ℝ)) : Prop :=
  ∀ ⦃x : Fin d → ℝ⦄, x ∈ C → ∀ ⦃y : Fin d → ℝ⦄, y ∈ C →
    ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → max s t = 1 → (fun i ↦ max (s * x i) (t * y i)) ∈ C

/-- Inverse $\mathbb{B}$-convexity: closure under $\min(s x, t y)$ for $s, t \ge 1$,
$\min(s, t) = 1$. -/
def IsInvBConvex {d : ℕ} (C : Set (Fin d → ℝ)) : Prop :=
  ∀ ⦃x : Fin d → ℝ⦄, x ∈ C → ∀ ⦃y : Fin d → ℝ⦄, y ∈ C →
    ∀ ⦃s t : ℝ⦄, 1 ≤ s → 1 ≤ t → min s t = 1 → (fun i ↦ min (s * x i) (t * y i)) ∈ C
theorem isBConvex_bConvexHull {l d : ℕ} (hl : 0 < l) {A : Fin l → Fin d → ℝ}
    (hA : ∀ k i, 0 ≤ A k i) : IsBConvex (bConvexHull A) := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  rintro x hx y hy s t hs ht hst
  obtain ⟨a, ha0, ⟨k₁, hk₁⟩, hxi⟩ := (mem_bConvexHull_iff_exists_eq_one hl A).mp hx
  obtain ⟨b, hb0, ⟨k₂, hk₂⟩, hyi⟩ := (mem_bConvexHull_iff_exists_eq_one hl A).mp hy
  refine ⟨fun k ↦ max (s * a k) (t * b k), fun k ↦ le_max_of_le_left (mul_nonneg hs (ha0 k).1),
    ?_, fun i ↦ ?_⟩
  · rw [ciSup_max, ciSup_mul_nonneg hs a, ciSup_mul_nonneg ht b,
      le_antisymm (ciSup_le fun k ↦ (ha0 k).2) (hk₁ ▸ le_ciSup (Set.finite_range a).bddAbove k₁),
      le_antisymm (ciSup_le fun k ↦ (hb0 k).2) (hk₂ ▸ le_ciSup (Set.finite_range b).bddAbove k₂),
      mul_one, mul_one, hst]
  · simp_rw [max_mul_of_nonneg _ _ (hA _ i), mul_assoc, ciSup_max,
      ciSup_mul_nonneg hs, ciSup_mul_nonneg ht, ← hxi i, ← hyi i]
theorem isInvBConvex_invBConvexHull {l d : ℕ} (hl : 0 < l) {A : Fin l → Fin d → ℝ}
    (hA : ∀ k i, 0 ≤ A k i) : IsInvBConvex (invBConvexHull A) := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  rintro x hx y hy s t hs ht hst
  obtain ⟨a, ha1, ⟨k₁, hk₁⟩, hxi⟩ := hx; obtain ⟨b, hb1, ⟨k₂, hk₂⟩, hyi⟩ := hy
  refine ⟨fun k ↦ min (s * a k) (t * b k), fun k ↦ le_min
    (one_mul (1 : ℝ) ▸ mul_le_mul hs (ha1 k) zero_le_one (zero_le_one.trans hs))
    (one_mul (1 : ℝ) ▸ mul_le_mul ht (hb1 k) zero_le_one (zero_le_one.trans ht)), ?_, fun i ↦ ?_⟩
  · rcases min_eq_iff.mp hst with ⟨rfl, h1t⟩ | ⟨rfl, h1s⟩
    · exact ⟨k₁, by simp [hk₁, one_mul (1 : ℝ) ▸ mul_le_mul h1t (hb1 k₁) zero_le_one
        (zero_le_one.trans h1t)]⟩
    · exact ⟨k₂, by simp [hk₂, one_mul (1 : ℝ) ▸ mul_le_mul h1s (ha1 k₂) zero_le_one
        (zero_le_one.trans h1s)]⟩
  · simp_rw [min_mul_of_nonneg _ _ (hA _ i), mul_assoc, ciInf_min,
      ciInf_mul_nonneg (zero_le_one.trans hs), ciInf_mul_nonneg (zero_le_one.trans ht),
      ← hxi i, ← hyi i]
theorem isCompact_bConvexHull {l d : ℕ} (hl : 0 < l) (A : Fin l → Fin d → ℝ) :
    IsCompact (bConvexHull A) := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  let S : Set (Fin l → ℝ) := (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) ∩ {t | ⨆ k, t k = 1}
  have himg : bConvexHull A = (fun (t : Fin l → ℝ) i ↦ ⨆ k, t k * A k i) '' S := by
    ext x; refine ⟨fun hx ↦ ?_, fun ⟨t, ⟨ht01, hsup⟩, hteq⟩ ↦ hteq ▸
      ⟨t, fun k ↦ (ht01 k (Set.mem_univ k)).1, hsup, fun _ ↦ rfl⟩⟩
    obtain ⟨t, ht01, ⟨k₀, hk₀⟩, hxi⟩ := (mem_bConvexHull_iff_exists_eq_one hl A).mp hx
    exact ⟨t, ⟨fun k _ ↦ ht01 k, le_antisymm (ciSup_le fun k ↦ (ht01 k).2)
      (hk₀ ▸ le_ciSup (Set.finite_range t).bddAbove k₀)⟩, funext fun i ↦ (hxi i).symm⟩
  rw [himg]; exact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_eq continuous_iSup_of_finite continuous_const)).image
    (continuous_pi fun i ↦ continuous_iSup_of_finite.comp
      (continuous_pi fun k ↦ (continuous_apply k).mul continuous_const))

private noncomputable def invVec {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ := fun i ↦ (x i)⁻¹
private lemma invVec_invVec {d : ℕ} (x : Fin d → ℝ) : invVec (invVec x) = x := by
  ext i; simp [invVec]

private lemma invVec_bConvexHull_eq_invBConvexHull {l d : ℕ} (hl : 0 < l)
    {A : Fin l → Fin d → ℝ} (hA : ∀ k i, 0 < A k i) :
    invVec '' bConvexHull (fun k i ↦ (A k i)⁻¹) = invBConvexHull A := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  let B : Fin l → Fin d → ℝ := fun k i ↦ (A k i)⁻¹
  have hB : ∀ k i, 0 < B k i := fun k i ↦ inv_pos.mpr (hA k i)
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨fun _ ↦ 1, fun _ ↦ le_rfl, ⟨⟨0, hl⟩, rfl⟩, fun i ↦ Fin.elim0 i⟩
    · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
      obtain ⟨t, ht01, ⟨k₀, hk₀⟩, hyi⟩ := (mem_bConvexHull_iff_exists_eq_one hl B).mp hy
      have hy_pos : ∀ i, B k₀ i ≤ y i := fun i ↦ hyi i ▸
        (by simpa [hk₀] using le_ciSup (Set.finite_range (fun k ↦ t k * B k i)).bddAbove k₀)
      let ε : ℝ := min 1 (⨅ k, ⨅ i, B k₀ i / B k i)
      have hε_pos : 0 < ε :=
        let ⟨k₁, hk₁⟩ := exists_eq_ciInf_of_finite (f := fun k ↦ ⨅ i, B k₀ i / B k i)
        let ⟨i₁, hi₁⟩ := exists_eq_ciInf_of_finite (f := fun i ↦ B k₀ i / B k₁ i)
        lt_min zero_lt_one (hk₁ ▸ hi₁ ▸ div_pos (hB k₀ i₁) (hB k₁ i₁))
      let t' : Fin l → ℝ := fun k ↦ max (t k) ε
      have ht'pos : ∀ k, 0 < t' k := fun k ↦ lt_of_lt_of_le hε_pos (le_max_right _ _)
      have ht'le : ∀ k, t' k ≤ 1 := fun k ↦ max_le (ht01 k).2 (min_le_left _ _)
      refine ⟨fun k ↦ (t' k)⁻¹, fun k ↦ (one_le_inv₀ (ht'pos k)).mpr (ht'le k),
        ⟨k₀, by simp [t', le_antisymm (ht'le k₀) (hk₀ ▸ le_max_left _ _)]⟩, fun i ↦ ?_⟩
      have hy_eq : y i = ⨆ k, t' k * B k i := by
        rw [hyi i]; refine le_antisymm (ciSup_le fun k ↦ le_ciSup_of_le
          (Set.finite_range _).bddAbove k (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (hB k i).le)) (ciSup_le fun k ↦ ?_)
        rw [max_mul_of_nonneg _ _ (hB k i).le]
        exact max_le (le_ciSup (Set.finite_range (fun j ↦ t j * B j i)).bddAbove k)
          (((le_div_iff₀ (hB k i)).mp ((min_le_right _ _).trans
            ((ciInf_le (Set.finite_range _).bddBelow k).trans
              (ciInf_le (Set.finite_range _).bddBelow i)))).trans (hyi i ▸ hy_pos i))
      obtain ⟨k₁, hk₁⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ t' k * B k i)
      have hterm_pos : ∀ k, 0 < t' k * B k i := fun k ↦ mul_pos (ht'pos k) (hB k i)
      rw [invVec, hy_eq]; refine le_antisymm (le_ciInf fun k ↦ ?_)
        ((ciInf_le (Set.finite_range (fun k ↦ (t' k)⁻¹ * A k i)).bddBelow k₁).trans_eq
          (by rw [← hk₁]; simp [B, mul_inv_rev, mul_comm]))
      simpa [B, mul_inv_rev, mul_comm, inv_inv] using (inv_le_inv₀ (hk₁ ▸ hterm_pos k₁)
        (hterm_pos k)).mpr (le_ciSup (Set.finite_range (fun j ↦ t' j * B j i)).bddAbove k)
  · rintro ⟨s, hs1, ⟨k₀, hk₀⟩, hxi⟩
    refine ⟨invVec x, (mem_bConvexHull_iff_exists_eq_one hl B).mpr ⟨fun k ↦ (s k)⁻¹,
      fun k ↦ ⟨inv_nonneg.mpr (zero_le_one.trans (hs1 k)), inv_le_one_of_one_le₀ (hs1 k)⟩,
      ⟨k₀, by simp [hk₀]⟩, fun i ↦ ?_⟩, invVec_invVec x⟩
    obtain ⟨k₁, hk₁⟩ := exists_eq_ciInf_of_finite (f := fun k ↦ s k * A k i)
    have hterm_pos : ∀ k, 0 < s k * A k i := fun k ↦ mul_pos (zero_lt_one.trans_le (hs1 k)) (hA k i)
    rw [invVec, hxi i]; refine le_antisymm ?_ (ciSup_le fun k ↦ ?_)
    · exact (by rw [← hk₁, mul_inv_rev, mul_comm] : (s k₁)⁻¹ * B k₁ i = (⨅ k, s k * A k i)⁻¹) ▸
        le_ciSup (Set.finite_range (fun k ↦ (s k)⁻¹ * B k i)).bddAbove k₁
    · simpa [B, mul_inv_rev, mul_comm] using (inv_le_inv₀ (hterm_pos k) (hk₁ ▸ hterm_pos k₁)).mpr
        (ciInf_le (Set.finite_range (fun j ↦ s j * A j i)).bddBelow k)
theorem isCompact_invBConvexHull {l d : ℕ} (hl : 0 < l) {A : Fin l → Fin d → ℝ}
    (hA : ∀ k i, 0 < A k i) : IsCompact (invBConvexHull A) := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  let B : Fin l → Fin d → ℝ := fun k i ↦ (A k i)⁻¹
  rw [← invVec_bConvexHull_eq_invBConvexHull hl hA]
  refine (isCompact_bConvexHull hl B).image_of_continuousOn fun y hy ↦
    continuousWithinAt_pi.mpr fun i ↦ ?_
  obtain ⟨t, _, ⟨k₀, hk₀⟩, hyi⟩ := (mem_bConvexHull_iff_exists_eq_one hl B).mp hy
  have hy_ge : B k₀ i ≤ y i :=
    hyi i ▸ (by simpa [hk₀] using le_ciSup (Set.finite_range (fun k ↦ t k * B k i)).bddAbove k₀)
  exact ((continuous_apply i).continuousAt.inv₀
    (lt_of_lt_of_le (inv_pos.mpr (hA k₀ i)) hy_ge).ne').continuousWithinAt

/-- Painlevé-Kuratowski sequential limit of sets `S : ℕ → Set X`. -/
def IsKuratowskiLimit {X : Type*} [TopologicalSpace X] (S : ℕ → Set X) (L : Set X) : Prop :=
  TopologicalSpace.seqSetLiminf S = L ∧ TopologicalSpace.seqSetLimsup S = L
lemma isKuratowskiLimit_iff_subset {X : Type*} [TopologicalSpace X] (S : ℕ → Set X) (L : Set X) :
    IsKuratowskiLimit S L ↔
      L ⊆ TopologicalSpace.seqSetLiminf S ∧ TopologicalSpace.seqSetLimsup S ⊆ L :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm.subset, h2.subset⟩, fun ⟨h1, h2⟩ ↦
    ⟨subset_antisymm ((TopologicalSpace.seqSetLiminf_subset_seqSetLimsup S).trans h2) h1,
     subset_antisymm h2 (h1.trans (TopologicalSpace.seqSetLiminf_subset_seqSetLimsup S))⟩⟩
theorem IsKuratowskiLimit.isClosed {X : Type*} [TopologicalSpace X] {S : ℕ → Set X} {L : Set X}
    (h : IsKuratowskiLimit S L) : IsClosed L := h.1 ▸ TopologicalSpace.isClosed_seqSetLiminf S
theorem IsKuratowskiLimit.unique {X : Type*} [TopologicalSpace X] {S : ℕ → Set X} {L₁ L₂ : Set X}
    (h₁ : IsKuratowskiLimit S L₁) (h₂ : IsKuratowskiLimit S L₂) : L₁ = L₂ := h₁.1.symm.trans h₂.1
theorem isKuratowskiLimit_congr {X : Type*} [TopologicalSpace X] {S T : ℕ → Set X} {L : Set X}
    (hST : ∀ᶠ m in atTop, S m = T m) (hS : IsKuratowskiLimit S L) : IsKuratowskiLimit T L :=
  (isKuratowskiLimit_iff_subset T L).mpr
    ⟨hS.1 ▸ TopologicalSpace.seqSetLiminf_mono (hST.mono fun _ h ↦ h.subset),
     (TopologicalSpace.seqSetLimsup_mono (hST.mono fun _ h ↦ h.symm.subset)).trans hS.2.subset⟩

theorem isKuratowskiLimit_iff_exists_tendsto_and_subseq {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] (S : ℕ → Set X) (L : Set X) :
    IsKuratowskiLimit S L ↔
      (∀ x ∈ L, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ ∀ᶠ n in atTop, u n ∈ S n) ∧
      (∀ (x : X) (φ : ℕ → ℕ) (u : ℕ → X),
        StrictMono φ → Tendsto u atTop (𝓝 x) → (∀ k, u k ∈ S (φ k)) → x ∈ L) := by
  rw [isKuratowskiLimit_iff_subset]; refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦
    TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp (h1 hx), fun x φ u hφ hu hS ↦
      h2 (TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mpr ⟨φ, u, hφ, hu, hS⟩)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦ TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr (h1 x hx),
      fun x hx ↦ let ⟨φ, u, hφ, hu, hS⟩ :=
        TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hx; h2 x φ u hφ hu hS⟩⟩

private theorem isKuratowskiLimit_of_image {d : ℕ} {f g : (Fin d → ℝ) → (Fin d → ℝ)}
    {S T : ℕ → Set (Fin d → ℝ)} {L : Set (Fin d → ℝ)}
    (hgf : ∀ x, g (f x) = x) (hT : ∀ᶠ m in atTop, T m = f '' S m)
    (hg_cont : ∀ y ∈ L, ContinuousAt g y)
    (hf_cont : ∀ (x : Fin d → ℝ) (φ : ℕ → ℕ) (u : ℕ → Fin d → ℝ),
      StrictMono φ → Tendsto u atTop (𝓝 x) → (∀ k, u k ∈ S (φ k)) → ContinuousAt f x)
    (hlim : IsKuratowskiLimit T L) : IsKuratowskiLimit S (g '' L) := by
  rw [isKuratowskiLimit_iff_exists_tendsto_and_subseq] at hlim ⊢; refine ⟨?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩; obtain ⟨v, hv_lim, hv_mem⟩ := hlim.1 y hy
    refine ⟨fun m ↦ g (v m), (hg_cont y hy).tendsto.comp hv_lim, ?_⟩
    filter_upwards [hT, hv_mem] with m hmT hvm
    rw [hmT] at hvm; obtain ⟨w, hwS, hweq⟩ := hvm; rwa [← hweq, hgf]
  · intro x φ u hφ hu hS; obtain ⟨N, hN⟩ := eventually_atTop.mp (hφ.tendsto_atTop.eventually hT)
    exact ⟨f x, hlim.2 (f x) (fun k ↦ φ (k + N)) (fun k ↦ f (u (k + N)))
      (hφ.comp (strictMono_id.add_const N))
      (((hf_cont x φ u hφ hu hS).tendsto.comp hu).comp (tendsto_add_atTop_nat N))
      fun k ↦ by rw [hN (k + N) (Nat.le_add_left _ _)]; exact ⟨u (k + N), hS (k + N), rfl⟩, hgf x⟩

/-- Briec–Horvath theorem: for $l \ge 1$, $A \subset \mathbb{R}_+^d$, and $\alpha_m \to +\infty$,
`phiConvexHull (α m) A` converges in the Painlevé–Kuratowski sense to `bConvexHull A`. -/
theorem phiConvexHull_isKuratowskiLimit_bConvexHull {l d : ℕ} (hl : 0 < l)
    {A : Fin l → Fin d → ℝ} (hA : ∀ k i, 0 ≤ A k i) {α : ℕ → ℝ} (hα : Tendsto α atTop atTop) :
    IsKuratowskiLimit (fun m ↦ phiConvexHull (α m) A) (bConvexHull A) := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  rw [isKuratowskiLimit_iff_exists_tendsto_and_subseq]; refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨t, ht01, ⟨k₀, hk₀⟩, hxi⟩ := (mem_bConvexHull_iff_exists_eq_one hl A).mp hx
    let denom : ℕ → ℝ := fun m ↦ ∑ k, (t k) ^ (α m)
    let u : ℕ → Fin d → ℝ := fun m i ↦
      (denom m) ^ (-(1 / α m)) * (∑ k, (t k * A k i) ^ (α m)) ^ (1 / α m)
    have hden_bounds : ∀ᶠ m in atTop, 1 ≤ denom m ∧ denom m ≤ (l : ℝ) :=
      (hα.eventually_gt_atTop 0).mono fun m hm ↦ ⟨by
        simpa [denom, hk₀] using Finset.single_le_sum (f := fun k ↦ (t k) ^ (α m))
          (fun k _ ↦ Real.rpow_nonneg (ht01 k).1 _) (Finset.mem_univ k₀),
        (Finset.sum_le_sum fun k _ ↦ Real.rpow_le_one (ht01 k).1 (ht01 k).2 hm.le).trans (by simp)⟩
    have hden_rpow : Tendsto (fun m ↦ (denom m) ^ (1 / α m)) atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_rpow_one_div_atTop hl_pos hα)
        ((hα.eventually_gt_atTop 0).and hden_bounds |>.mono fun _ ⟨hm, h1, _⟩ ↦
          Real.one_le_rpow h1 (one_div_pos.mpr hm).le)
        ((hα.eventually_gt_atTop 0).and hden_bounds |>.mono fun _ ⟨hm, h1, hl_le⟩ ↦
          Real.rpow_le_rpow (zero_le_one.trans h1) hl_le (one_div_pos.mpr hm).le)
    have hden_inv : Tendsto (fun m ↦ (denom m) ^ (-(1 / α m))) atTop (𝓝 1) := by
      rw [tendsto_congr' (hden_bounds.mono fun _ ⟨h1, _⟩ ↦ Real.rpow_neg (zero_le_one.trans h1) _)]
      simpa using hden_rpow.inv₀ one_ne_zero
    refine ⟨u, tendsto_pi_nhds.mpr fun i ↦ by
      have hnum : Tendsto (fun m ↦ (∑ k, (t k * A k i) ^ (α m)) ^ (1 / α m)) atTop (𝓝 (x i)) := by
        simpa [← hxi i] using tendsto_rpow_sum_eq_iSup hl hα
          (Eventually.of_forall fun _ k ↦ mul_nonneg (ht01 k).1 (hA k i)) fun _ ↦ tendsto_const_nhds
      simpa [u] using hden_inv.mul hnum, ?_⟩
    filter_upwards [hα.eventually_gt_atTop 0, hden_bounds] with m hm ⟨hden1, _⟩
    rw [phiConvexHull_eq_rpow_of_nonneg (α m) hA]
    have hden_pos : 0 < denom m := zero_lt_one.trans_le hden1
    let N : ℝ := (denom m) ^ (1 / α m)
    have hN_pos : 0 < N := Real.rpow_pos_of_pos hden_pos _
    have hN_pow : N ^ (α m) = denom m := by
      simp only [N, ← Real.rpow_mul hden_pos.le, one_div_mul_cancel hm.ne', Real.rpow_one]
    refine ⟨fun k ↦ t k / N, fun k ↦ div_nonneg (ht01 k).1 hN_pos.le, ?_, fun i ↦ ?_⟩
    · simp_rw [show ∀ k, (t k / N) ^ (α m) = (t k) ^ (α m) / denom m from fun k ↦ by
        rw [Real.div_rpow (ht01 k).1 hN_pos.le, hN_pow], div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ hden_pos.ne'
    · have hsum_eq : (∑ k, (t k / N) ^ (α m) * (A k i) ^ (α m)) =
          (∑ k, (t k * A k i) ^ (α m)) / denom m := by
        rw [div_eq_mul_inv, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Real.div_rpow (ht01 k).1 hN_pos.le, hN_pow, Real.mul_rpow (ht01 k).1 (hA k i),
            div_eq_mul_inv, mul_right_comm]
      dsimp only [u]; rw [hsum_eq, Real.div_rpow (Finset.sum_nonneg fun k _ ↦
        Real.rpow_nonneg (mul_nonneg (ht01 k).1 (hA k i)) _) hden_pos.le,
        mul_comm, Real.rpow_neg hden_pos.le, ← div_eq_mul_inv]
  · intro x φ u hφ hu hS
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hα.comp hφ.tendsto_atTop).eventually_gt_atTop 0)
    let γ : ℕ → ℝ := fun n ↦ α (φ (n + N₀))
    have hγ_pos : ∀ n, 0 < γ n := fun n ↦ hN₀ (n + N₀) (Nat.le_add_left _ _)
    have hγ : Tendsto γ atTop atTop := (hα.comp hφ.tendsto_atTop).comp (tendsto_add_atTop_nat N₀)
    have hex_t : ∀ n, ∃ t : Fin l → ℝ, (∀ k, 0 ≤ t k ∧ t k ≤ 1) ∧ ∑ k, (t k) ^ (γ n) = 1 ∧
        ∀ i, u (n + N₀) i = (∑ k, (t k) ^ (γ n) * (A k i) ^ (γ n)) ^ (1 / γ n) := fun n ↦ by
      have hm := hS (n + N₀); rw [phiConvexHull_eq_rpow_of_nonneg (γ n) hA] at hm
      obtain ⟨t, ht0, ht1, hui⟩ := hm
      refine ⟨t, fun k ↦ ⟨ht0 k, ?_⟩, ht1, hui⟩; by_contra hgt; push Not at hgt
      have hlt1 : 1 < (t k) ^ (γ n) := by simpa using Real.rpow_lt_rpow zero_le_one hgt (hγ_pos n)
      linarith [ht1 ▸ Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (ht0 j) _)
        (Finset.mem_univ k)]
    choose t ht using hex_t
    obtain ⟨tlim, htlim_mem, ψ, hψ, htlim⟩ :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
        (x := t) (fun n k _ ↦ (ht n).1 k)
    let β : ℕ → ℝ := fun j ↦ γ (ψ j)
    have hβ : Tendsto β atTop atTop := hγ.comp hψ.tendsto_atTop
    have htlim_sup : ⨆ k, tlim k = 1 := by
      have hbounds : ∀ j, (1 / (l : ℝ)) ^ (1 / β j) ≤ ⨆ k, t (ψ j) k ∧ (⨆ k, t (ψ j) k) ≤ 1 :=
        fun j ↦ by
          obtain ⟨ht01, hsum1, _⟩ := ht (ψ j)
          let M := ⨆ k, t (ψ j) k
          have hM0 : 0 ≤ M := le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, hl⟩ (ht01 _).1
          have hsum_le : 1 ≤ (l : ℝ) * M ^ (β j) := hsum1.symm.trans_le
            ((Finset.sum_le_sum fun k _ ↦ Real.rpow_le_rpow (ht01 k).1
              (show t (ψ j) k ≤ M from le_ciSup (Set.finite_range _).bddAbove k)
              (hγ_pos (ψ j)).le).trans (by simp [β]))
          have hrpow := Real.rpow_le_rpow (div_pos one_pos hl_pos).le
            ((div_le_iff₀' hl_pos).mpr hsum_le) (one_div_pos.mpr (hγ_pos (ψ j))).le
          rw [← Real.rpow_mul hM0, mul_one_div_cancel (hγ_pos (ψ j)).ne', Real.rpow_one] at hrpow
          exact ⟨hrpow, ciSup_le fun k ↦ (ht01 k).2⟩
      have hlim_sup := tendsto_iSup_of_finite fun k ↦
        (continuous_apply k).continuousAt.tendsto.comp htlim
      exact le_antisymm (le_of_tendsto hlim_sup (Eventually.of_forall fun j ↦ (hbounds j).2))
        (le_of_tendsto_of_tendsto' (tendsto_rpow_one_div_atTop (div_pos one_pos hl_pos) hβ) hlim_sup
          fun j ↦ (hbounds j).1)
    refine ⟨tlim, fun k ↦ (htlim_mem k (Set.mem_univ k)).1, htlim_sup, fun i ↦ ?_⟩
    have hu_sub := ((continuous_apply i).continuousAt.tendsto.comp hu).comp
      ((tendsto_add_atTop_nat N₀).comp hψ.tendsto_atTop)
    have hsum_sub := tendsto_rpow_sum_eq_iSup hl hβ
      (Eventually.of_forall fun j k ↦ mul_nonneg ((ht (ψ j)).1 k).1 (hA k i))
      fun k ↦ ((continuous_apply k).continuousAt.tendsto.comp htlim).mul_const (A k i)
    have heq_u : ∀ j, u (ψ j + N₀) i = (∑ k, (t (ψ j) k * A k i) ^ (β j)) ^ (1 / β j) :=
      fun j ↦ ((ht (ψ j)).2.2 i).trans (congrArg (fun z ↦ z ^ (1 / β j)) (Finset.sum_congr rfl
        fun k _ ↦ (Real.mul_rpow ((ht (ψ j)).1 k).1 (hA k i)).symm))
    simp_rw [← heq_u] at hsum_sub; exact tendsto_nhds_unique hu_sub hsum_sub

/-- Adilov–Yesilce theorem: for $l \ge 1$, strictly positive $A \subset \mathbb{R}_{++}^d$,
and $\alpha_m \to -\infty$, `phiNegConvexHull (α m) A` converges to `invBConvexHull A`. -/
theorem phiNegConvexHull_isKuratowskiLimit_invBConvexHull {l d : ℕ} (hl : 0 < l)
    {A : Fin l → Fin d → ℝ} (hA : ∀ k i, 0 < A k i) {α : ℕ → ℝ} (hα : Tendsto α atTop atBot) :
    IsKuratowskiLimit (fun m ↦ phiNegConvexHull (α m) A) (invBConvexHull A) := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  let B : Fin l → Fin d → ℝ := fun k i ↦ (A k i)⁻¹
  have hB : ∀ k i, 0 < B k i := fun k i ↦ inv_pos.mpr (hA k i)
  have hlim_B := phiConvexHull_isKuratowskiLimit_bConvexHull hl (fun k i ↦ (hB k i).le)
    (tendsto_neg_atTop_iff.mpr hα)
  let c : Fin d → ℝ := fun i ↦ ⨅ k, A k i
  have hc : ∀ i, 0 < c i := fun i ↦ by
    obtain ⟨k₀, hk₀⟩ := exists_eq_ciInf_of_finite (f := fun k ↦ A k i)
    dsimp only [c]; rw [← hk₀]; exact hA k₀ i
  have hα_neg : ∀ᶠ m in atTop, α m < 0 := hα (Iio_mem_atBot 0)
  have hT : ∀ᶠ m in atTop, phiConvexHull (-α m) B = invVec '' phiNegConvexHull (α m) A := by
    refine hα_neg.mono fun m hm ↦ ?_
    have hγ : 0 < -α m := neg_pos.mpr hm
    have hBA : ∀ k i, (B k i) ^ (-α m) = (A k i) ^ (α m) := fun k i ↦ by
      rw [show B k i = (A k i)⁻¹ from rfl, Real.inv_rpow (hA k i).le,
        Real.rpow_neg (hA k i).le, inv_inv]
    rw [phiConvexHull_eq_rpow_of_nonneg (-α m) (fun k i ↦ (hB k i).le)]
    ext y; constructor
    · rintro ⟨t, ht0, ht1, hy⟩
      refine ⟨invVec y, ⟨fun k ↦ (t k) ^ (-α m), fun k ↦ Real.rpow_nonneg (ht0 k) _, ht1,
        fun i ↦ ?_⟩, invVec_invVec y⟩
      have hpos := sum_mul_pos_of_simplex (fun k ↦ Real.rpow_nonneg (ht0 k) _) ht1
        fun k ↦ Real.rpow_pos_of_pos (hB k i) (-α m)
      have hsum : (∑ k, (t k) ^ (-α m) * (A k i) ^ (α m)) =
          ∑ k, (t k) ^ (-α m) * (B k i) ^ (-α m) := Finset.sum_congr rfl fun k _ ↦ by rw [hBA]
      rw [invVec, hy i, hsum, show (1 : ℝ) / α m = -(1 / (-α m)) by field_simp,
        Real.rpow_neg hpos.le]
    · rintro ⟨x, ⟨s, hs0, hs1, hx⟩, rfl⟩
      refine ⟨fun k ↦ (s k) ^ (1 / (-α m)), fun k ↦ Real.rpow_nonneg (hs0 k) _,
        (Finset.sum_congr rfl fun k _ ↦ by
          rw [← Real.rpow_mul (hs0 k), one_div_mul_cancel hγ.ne', Real.rpow_one]).trans hs1,
        fun i ↦ ?_⟩
      have hpos := sum_mul_pos_of_simplex hs0 hs1 fun k ↦ Real.rpow_pos_of_pos (hA k i) (α m)
      have hsum : (∑ k, ((s k) ^ (1 / (-α m))) ^ (-α m) * (B k i) ^ (-α m)) =
          ∑ k, s k * (A k i) ^ (α m) := Finset.sum_congr rfl fun k _ ↦ by
        rw [← Real.rpow_mul (hs0 k), one_div_mul_cancel hγ.ne', Real.rpow_one, hBA]
      rw [invVec, hx i, hsum, show (1 : ℝ) / α m = -(1 / (-α m)) by field_simp,
        Real.rpow_neg hpos.le, inv_inv]
  have hS_bound : ∀ᶠ m in atTop, ∀ x ∈ phiNegConvexHull (α m) A, ∀ i, c i ≤ x i := by
    refine hα_neg.mono fun m hm x ⟨s, hs0, hs1, hxi⟩ i ↦ ?_
    have hsum_le : ∑ k, s k * (A k i) ^ (α m) ≤ (c i) ^ (α m) := (Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hc i)
        (ciInf_le (Set.finite_range _).bddBelow k) hm.le) (hs0 k)).trans
      (by rw [← Finset.sum_mul, hs1, one_mul])
    have hr := Real.rpow_le_rpow_of_nonpos (sum_mul_pos_of_simplex hs0 hs1 fun k ↦
      Real.rpow_pos_of_pos (hA k i) (α m)) hsum_le (one_div_neg.mpr hm).le
    rwa [← Real.rpow_mul (hc i).le, mul_one_div_cancel hm.ne, Real.rpow_one, ← hxi i] at hr
  rw [← invVec_bConvexHull_eq_invBConvexHull hl hA]
  refine isKuratowskiLimit_of_image invVec_invVec hT (fun y hy ↦ continuousAt_pi.mpr fun i ↦ by
    obtain ⟨t, _, ⟨k₀, hk₀⟩, hyi⟩ := (mem_bConvexHull_iff_exists_eq_one hl B).mp hy
    have hsup : B k₀ i ≤ ⨆ k, t k * B k i := by
      simpa [hk₀] using le_ciSup (Set.finite_range (fun k ↦ t k * B k i)).bddAbove k₀
    exact (continuous_apply i).continuousAt.inv₀ (lt_of_lt_of_le (hB k₀ i) (hyi i ▸ hsup)).ne')
    (fun x φ u hφ hu hS ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hφ.tendsto_atTop.eventually hS_bound)
      exact continuousAt_pi.mpr fun i ↦ (continuous_apply i).continuousAt.inv₀
        (lt_of_lt_of_le (hc i) (ge_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hu)
          (eventually_atTop.mpr ⟨N, fun k hk ↦ hN k hk (u k) (hS k) i⟩))).ne') hlim_B

end BConvexity

/-! ### Part 4: Kolm–Pollack Form and $\psi_\alpha$-Convexity -/

section KolmPollack

/-- Kolm–Pollack binary addition $\lambda \stackrel{\alpha}{\oplus} \mu$. -/
noncomputable def kpAdd (α a b : ℝ) : ℝ :=
  (1 / α) * Real.log (Real.exp (α * a) + Real.exp (α * b))
lemma kpAdd_comm (α a b : ℝ) : kpAdd α a b = kpAdd α b a := by simp only [kpAdd, add_comm]
lemma kpAdd_neg_param (α a b : ℝ) : kpAdd (-α) (-a) (-b) = -kpAdd α a b := by
  simp [kpAdd, mul_neg, neg_mul]
lemma exp_mul_kpAdd {α : ℝ} (hα : α ≠ 0) (a b : ℝ) :
    Real.exp (α * kpAdd α a b) = Real.exp (α * a) + Real.exp (α * b) := by
  rw [kpAdd, ← mul_assoc, mul_one_div_cancel hα, one_mul,
    Real.exp_log (add_pos (Real.exp_pos _) (Real.exp_pos _))]
lemma kpAdd_assoc {α : ℝ} (hα : α ≠ 0) (a b c : ℝ) :
    kpAdd α (kpAdd α a b) c = kpAdd α a (kpAdd α b c) := by
  apply mul_left_cancel₀ hα; apply Real.exp_injective; simp only [exp_mul_kpAdd hα, add_assoc]
lemma kpAdd_add_right {α : ℝ} (hα : α ≠ 0) (a b c : ℝ) :
    kpAdd α a b + c = kpAdd α (a + c) (b + c) := by
  apply mul_left_cancel₀ hα; apply Real.exp_injective
  simp only [mul_add, Real.exp_add, exp_mul_kpAdd hα, add_mul]
lemma kpAdd_zero_zero (α : ℝ) : kpAdd α 0 0 = Real.log 2 / α := by
  simp [kpAdd, one_add_one_eq_two, div_eq_mul_inv, mul_comm]
theorem kpAdd_one_zero_zero_ne_zero : kpAdd 1 0 0 ≠ 0 := by
  rw [kpAdd_zero_zero 1, div_one]
  exact Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
theorem kpAdd_self_ne {α : ℝ} (hα : α ≠ 0) (a : ℝ) : kpAdd α a a ≠ a := by
  have h : kpAdd α a a = a + Real.log 2 / α := by
    rw [kpAdd, ← two_mul, Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, mul_add]
    field_simp [hα]; ring
  rw [h]; intro heq
  exact Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    ((div_eq_zero_iff.mp (by linarith : Real.log 2 / α = 0)).resolve_right hα)
lemma lt_kpAdd_max {α : ℝ} (hα : 0 < α) (a b : ℝ) : max a b < kpAdd α a b := by
  have hlt : Real.exp (α * max a b) < Real.exp (α * a) + Real.exp (α * b) := by
    rcases le_total a b with hab | hba <;> [rw [max_eq_right hab]; rw [max_eq_left hba]]
    · exact lt_add_of_pos_left _ (Real.exp_pos _)
    · exact lt_add_of_pos_right _ (Real.exp_pos _)
  rw [kpAdd, one_div_mul_eq_div, lt_div_iff₀ hα, mul_comm]
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlt
lemma kpAdd_le_max_add {α : ℝ} (hα : 0 < α) (a b : ℝ) :
    kpAdd α a b ≤ max a b + Real.log 2 / α := by
  have hle : Real.exp (α * a) + Real.exp (α * b) ≤ 2 * Real.exp (α * max a b) := by
    linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left a b) hα.le),
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right a b) hα.le)]
  have hlog : Real.log (Real.exp (α * a) + Real.exp (α * b)) ≤ Real.log 2 + α * max a b := by
    have := Real.log_le_log (add_pos (Real.exp_pos _) (Real.exp_pos _)) hle
    rwa [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at this
  rw [kpAdd, one_div_mul_eq_div, div_le_iff₀ hα]
  linarith [show (max a b + Real.log 2 / α) * α = α * max a b + Real.log 2 by field_simp [hα.ne']]
lemma kpAdd_lt_min {α : ℝ} (hα : α < 0) (a b : ℝ) : kpAdd α a b < min a b := by
  have h := lt_kpAdd_max (neg_pos.mpr hα) (-a) (-b); rw [kpAdd_neg_param, max_neg_neg] at h
  linarith
lemma min_add_le_kpAdd {α : ℝ} (hα : α < 0) (a b : ℝ) :
    min a b + Real.log 2 / α ≤ kpAdd α a b := by
  have h := kpAdd_le_max_add (neg_pos.mpr hα) (-a) (-b); rw [kpAdd_neg_param, max_neg_neg] at h
  linarith

/-- Kolm–Pollack addition extended to $\mathbb{M}_\alpha = \mathbb{R} \cup \{-\infty\}$. -/
noncomputable def kpAddBot (α : ℝ) : WithBot ℝ → WithBot ℝ → WithBot ℝ
  | ⊥, b => b | a, ⊥ => a | (a : ℝ), (b : ℝ) => (kpAdd α a b : ℝ)
@[simp] lemma kpAddBot_bot_left (α : ℝ) (a : WithBot ℝ) : kpAddBot α ⊥ a = a := by
  cases a using WithBot.recBotCoe <;> rfl
@[simp] lemma kpAddBot_bot_right (α : ℝ) (a : WithBot ℝ) : kpAddBot α a ⊥ = a := by
  cases a using WithBot.recBotCoe <;> rfl
@[simp] lemma kpAddBot_coe_coe (α a b : ℝ) :
    kpAddBot α (a : WithBot ℝ) (b : WithBot ℝ) = (kpAdd α a b : ℝ) := rfl
lemma kpAddBot_comm (α : ℝ) (a b : WithBot ℝ) : kpAddBot α a b = kpAddBot α b a := by
  cases a using WithBot.recBotCoe <;> cases b using WithBot.recBotCoe <;> simp [kpAdd_comm]
lemma kpAddBot_assoc {α : ℝ} (hα : α ≠ 0) (a b c : WithBot ℝ) :
    kpAddBot α (kpAddBot α a b) c = kpAddBot α a (kpAddBot α b c) := by
  cases a using WithBot.recBotCoe <;> cases b using WithBot.recBotCoe <;>
    cases c using WithBot.recBotCoe <;> simp [kpAdd_assoc hα]
lemma kpAddBot_add_right {α : ℝ} (hα : α ≠ 0) (a b c : WithBot ℝ) :
    kpAddBot α a b + c = kpAddBot α (a + c) (b + c) := by
  cases a using WithBot.recBotCoe <;> cases b using WithBot.recBotCoe <;>
    cases c using WithBot.recBotCoe <;> simp [← WithBot.coe_add, kpAdd_add_right hα]

/-- Kolm–Pollack addition extended to $\mathbb{M}_\alpha = \mathbb{R} \cup \{+\infty\}$. -/
noncomputable def kpAddTop (α : ℝ) : WithTop ℝ → WithTop ℝ → WithTop ℝ
  | ⊤, b => b | a, ⊤ => a | (a : ℝ), (b : ℝ) => (kpAdd α a b : ℝ)
@[simp] lemma kpAddTop_top_left (α : ℝ) (a : WithTop ℝ) : kpAddTop α ⊤ a = a := by
  cases a using WithTop.recTopCoe <;> rfl
@[simp] lemma kpAddTop_top_right (α : ℝ) (a : WithTop ℝ) : kpAddTop α a ⊤ = a := by
  cases a using WithTop.recTopCoe <;> rfl
@[simp] lemma kpAddTop_coe_coe (α a b : ℝ) :
    kpAddTop α (a : WithTop ℝ) (b : WithTop ℝ) = (kpAdd α a b : ℝ) := rfl
lemma kpAddTop_comm (α : ℝ) (a b : WithTop ℝ) : kpAddTop α a b = kpAddTop α b a := by
  cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe <;> simp [kpAdd_comm]
lemma kpAddTop_assoc {α : ℝ} (hα : α ≠ 0) (a b c : WithTop ℝ) :
    kpAddTop α (kpAddTop α a b) c = kpAddTop α a (kpAddTop α b c) := by
  cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe <;>
    cases c using WithTop.recTopCoe <;> simp [kpAdd_assoc hα]
lemma kpAddTop_add_right {α : ℝ} (hα : α ≠ 0) (a b c : WithTop ℝ) :
    kpAddTop α a b + c = kpAddTop α (a + c) (b + c) := by
  cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe <;>
    cases c using WithTop.recTopCoe <;> simp [← WithTop.coe_add, kpAdd_add_right hα]

/-- The scalar exponential map $\varsigma_\alpha(t) = e^{\alpha t}$. -/
noncomputable def varsigma (α t : ℝ) : ℝ := Real.exp (α * t)
lemma varsigma_eq_powerIso_exp (α t : ℝ) : varsigma α t = powerIso α (Real.exp t) := by
  rw [varsigma, powerIso_nonneg (Real.exp_pos t).le, ← Real.exp_mul, mul_comm]

/-- Elementwise exponential map $\sigma_\alpha(x) = (e^{\alpha x_1}, \dots, e^{\alpha x_d})$. -/
noncomputable def sigmaMap {d : ℕ} (α : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ Real.exp (α * x i)
@[simp, grind =] lemma sigmaMap_apply {d : ℕ} (α : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    sigmaMap α x i = Real.exp (α * x i) := rfl

/-- Coordinatewise inverse map $\sigma_\alpha^{-1}(y) = \frac{1}{\alpha}\mathbf{ln}(y)$. -/
noncomputable def sigmaInvMap {d : ℕ} (α : ℝ) (y : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ (1 / α) * Real.log (y i)
lemma sigmaInvMap_sigmaMap {d : ℕ} {α : ℝ} (hα : α ≠ 0) (x : Fin d → ℝ) :
    sigmaInvMap α (sigmaMap α x) = x := by
  ext i; simp only [sigmaInvMap, sigmaMap, Real.log_exp]; field_simp [hα]
lemma sigmaMap_sigmaInvMap {d : ℕ} {α : ℝ} (hα : α ≠ 0) {y : Fin d → ℝ} (hy : ∀ i, 0 < y i) :
    sigmaMap α (sigmaInvMap α y) = y := by
  ext i; simp only [sigmaMap, sigmaInvMap, ← mul_assoc, mul_one_div_cancel hα, one_mul,
    Real.exp_log (hy i)]
lemma sigmaMap_injective {d : ℕ} {α : ℝ} (hα : α ≠ 0) :
    Function.Injective (sigmaMap (d := d) α) := fun x y h ↦ by
  have := congrArg (sigmaInvMap α) h
  rwa [sigmaInvMap_sigmaMap hα x, sigmaInvMap_sigmaMap hα y] at this

/-- $\psi_\alpha$-convexity ($\alpha \neq 0$): closure under $(s + x) \stackrel{\alpha}{\oplus}
(t + y)$ when $s \stackrel{\alpha}{\oplus} t = 0$. -/
def IsPsiConvex {d : ℕ} (α : ℝ) (M : Set (Fin d → ℝ)) : Prop :=
  ∀ ⦃x : Fin d → ℝ⦄, x ∈ M → ∀ ⦃y : Fin d → ℝ⦄, y ∈ M →
    ∀ ⦃s t : ℝ⦄, kpAdd α s t = 0 → (fun i ↦ kpAdd α (s + x i) (t + y i)) ∈ M
lemma kpAdd_eq_zero_iff {α s t : ℝ} (hα : α ≠ 0) :
    kpAdd α s t = 0 ↔ Real.exp (α * s) + Real.exp (α * t) = 1 :=
  ⟨fun h ↦ by simpa [exp_mul_kpAdd hα] using congrArg (fun r ↦ Real.exp (α * r)) h,
   fun h ↦ by simp [kpAdd, h]⟩
lemma kpAdd_eq_zero_neg_of_pos {α s t : ℝ} (hα : 0 < α) (h : kpAdd α s t = 0) : s < 0 ∧ t < 0 := by
  have h1 := (kpAdd_eq_zero_iff hα.ne').mp h
  have hs : α * s < 0 := Real.exp_lt_one_iff.mp (by linarith [Real.exp_pos (α * t)])
  have ht : α * t < 0 := Real.exp_lt_one_iff.mp (by linarith [Real.exp_pos (α * s)])
  exact ⟨(mul_neg_iff.mp hs).elim (fun h ↦ h.2) (fun h ↦ absurd hα h.1.asymm),
    (mul_neg_iff.mp ht).elim (fun h ↦ h.2) (fun h ↦ absurd hα h.1.asymm)⟩
lemma kpAdd_eq_zero_pos_of_neg {α s t : ℝ} (hα : α < 0) (h : kpAdd α s t = 0) : 0 < s ∧ 0 < t := by
  have h1 := (kpAdd_eq_zero_iff hα.ne).mp h
  have hs : α * s < 0 := Real.exp_lt_one_iff.mp (by linarith [Real.exp_pos (α * t)])
  have ht : α * t < 0 := Real.exp_lt_one_iff.mp (by linarith [Real.exp_pos (α * s)])
  exact ⟨(mul_neg_iff.mp hs).elim (fun h ↦ absurd hα h.1.asymm) (fun h ↦ h.2),
    (mul_neg_iff.mp ht).elim (fun h ↦ absurd hα h.1.asymm) (fun h ↦ h.2)⟩

/-- For $\alpha \neq 0$, $M \subseteq \mathbb{R}^d$ is $\psi_\alpha$-convex iff $\sigma_\alpha(M)$
is convex. -/
theorem isPsiConvex_iff_convex_sigmaMap {d : ℕ} {α : ℝ} (hα : α ≠ 0) (M : Set (Fin d → ℝ)) :
    IsPsiConvex α M ↔ Convex ℝ (sigmaMap α '' M) := by
  constructor
  · rintro hM _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; exact ⟨y, hy, by simp⟩
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [add_zero] at hab; subst hab; exact ⟨x, hx, by simp⟩
    let s := (1 / α) * Real.log a; let t := (1 / α) * Real.log b
    have hs : Real.exp (α * s) = a := by
      dsimp only [s]; rw [← mul_assoc, mul_one_div_cancel hα, one_mul, Real.exp_log ha_pos]
    have ht : Real.exp (α * t) = b := by
      dsimp only [t]; rw [← mul_assoc, mul_one_div_cancel hα, one_mul, Real.exp_log hb_pos]
    refine ⟨fun i ↦ kpAdd α (s + x i) (t + y i), hM hx hy ((kpAdd_eq_zero_iff hα).mpr
      (by rw [hs, ht, hab])), ?_⟩
    ext i; simp only [sigmaMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      exp_mul_kpAdd hα, mul_add, Real.exp_add, hs, ht]
  · intro hconv x hx y hy s t hadd
    obtain ⟨z, hz, hzeq⟩ := hconv ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      (Real.exp_pos _).le (Real.exp_pos _).le ((kpAdd_eq_zero_iff hα).mp hadd)
    rwa [show (fun i ↦ kpAdd α (s + x i) (t + y i)) = z by
      ext i; have hi := congrFun hzeq i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sigmaMap_apply] at hi
      rw [kpAdd, mul_add, mul_add, Real.exp_add, Real.exp_add, ← hi, Real.log_exp]; field_simp [hα]]

/-- The $\sigma_\alpha$-convex hull $Co^{\sigma_\alpha}(A)$ for $\alpha \neq 0$. -/
noncomputable def sigmaConvexHull {l d : ℕ} (α : ℝ) (A : Fin l → Fin d → ℝ) : Set (Fin d → ℝ) :=
  { x | ∃ s : Fin l → ℝ, (∀ k, 0 ≤ s k) ∧ (∑ k, s k = 1) ∧
    ∀ i, x i = (1 / α) * Real.log (∑ k, s k * Real.exp (α * A k i)) }

/-- Coordinatewise exponential map $\mathbf{exp}(x)_i = e^{x_i}$. -/
noncomputable def expVec {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ := fun i ↦ Real.exp (x i)
/-- Coordinatewise natural logarithm map $\mathbf{ln}(y)_i = \ln(y_i)$. -/
noncomputable def logVec {d : ℕ} (y : Fin d → ℝ) : Fin d → ℝ := fun i ↦ Real.log (y i)
/-- Entrywise matrix exponential map $\exp(A)_{k, i} = e^{A_{k, i}}$. -/
noncomputable def expMat {l d : ℕ} (A : Fin l → Fin d → ℝ) : Fin l → Fin d → ℝ :=
  fun k i ↦ Real.exp (A k i)
lemma logVec_expVec {d : ℕ} (x : Fin d → ℝ) : logVec (expVec x) = x := by
  ext i; simp [logVec, expVec]
lemma expVec_logVec {d : ℕ} {y : Fin d → ℝ} (hy : ∀ i, 0 < y i) : expVec (logVec y) = y := by
  ext i; simp [expVec, logVec, Real.exp_log (hy i)]

theorem sigmaConvexHull_eq_preimage_convexHull {l d : ℕ} {α : ℝ} (hα : α ≠ 0)
    (A : Fin l → Fin d → ℝ) :
    sigmaConvexHull α A = sigmaMap α ⁻¹' convexHull ℝ (sigmaMap α '' Set.range A) := by
  ext x; constructor
  · rintro ⟨s, hs0, hs1, hxi⟩
    refine (mem_convexHull_image_range_iff_fin (sigmaMap α) A).mpr ⟨s, hs0, hs1, ?_⟩
    ext i; have hpos := sum_mul_pos_of_simplex hs0 hs1 fun k ↦ Real.exp_pos (α * A k i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sigmaMap_apply, hxi i]
    rw [← mul_assoc, mul_one_div_cancel hα, one_mul, Real.exp_log hpos]
  · intro hx
    obtain ⟨s, hs0, hs1, hxeq⟩ := (mem_convexHull_image_range_iff_fin (sigmaMap α) A).mp hx
    refine ⟨s, hs0, hs1, fun i ↦ ?_⟩
    have hi := congrFun hxeq i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      sigmaMap_apply] at hi; rw [hi, Real.log_exp]; field_simp [hα]
private lemma sum_sigmaMap_pos {l d : ℕ} {α : ℝ} {A : Fin l → Fin d → ℝ} {s : Fin l → ℝ}
    (hs0 : ∀ k, 0 ≤ s k) (hs1 : ∑ k, s k = 1) (i : Fin d) :
    0 < (∑ k, s k • sigmaMap α (A k)) i := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sigmaMap_apply]
  exact sum_mul_pos_of_simplex hs0 hs1 fun k ↦ Real.exp_pos _
theorem sigmaConvexHull_eq_image_convexHull {l d : ℕ} {α : ℝ} (hα : α ≠ 0)
    (A : Fin l → Fin d → ℝ) :
    sigmaConvexHull α A = sigmaInvMap α '' convexHull ℝ (sigmaMap α '' Set.range A) := by
  rw [sigmaConvexHull_eq_preimage_convexHull hα]; ext x; constructor
  · exact fun hx ↦ ⟨sigmaMap α x, hx, sigmaInvMap_sigmaMap hα x⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, hs0, hs1, rfl⟩ := (mem_convexHull_image_range_iff_fin (sigmaMap α) A).mp hy
    rw [Set.mem_preimage, sigmaMap_sigmaInvMap hα (sum_sigmaMap_pos hs0 hs1)]
    exact (mem_convexHull_image_range_iff_fin (sigmaMap α) A).mpr ⟨s, hs0, hs1, rfl⟩
theorem subset_sigmaConvexHull {l d : ℕ} {α : ℝ} (hα : α ≠ 0) (A : Fin l → Fin d → ℝ) :
    Set.range A ⊆ sigmaConvexHull α A := by
  rw [sigmaConvexHull_eq_preimage_convexHull hα]; rintro _ ⟨k, rfl⟩
  exact subset_convexHull ℝ _ ⟨A k, ⟨k, rfl⟩, rfl⟩
theorem sigmaConvexHull_eq_log_phiConvexHull_exp {l d : ℕ} {α : ℝ} (hα : 0 < α)
    (A : Fin l → Fin d → ℝ) : sigmaConvexHull α A = logVec '' phiConvexHull α (expMat A) := by
  rw [phiConvexHull_eq_rpow_of_nonneg (A := expMat A) α fun k i ↦ (Real.exp_pos (A k i)).le]
  have hpow : ∀ (t : Fin l → ℝ) i, ∑ k, (t k) ^ α * (expMat A k i) ^ α =
      ∑ k, (t k) ^ α * Real.exp (α * A k i) := fun t i ↦ Finset.sum_congr rfl fun k _ ↦ by
    rw [expMat, ← Real.exp_mul, mul_comm (A k i) α]
  ext x; constructor
  · rintro ⟨s, hs0, hs1, hxi⟩
    refine ⟨expVec x, ⟨fun k ↦ (s k) ^ (1 / α), fun k ↦ Real.rpow_nonneg (hs0 k) _,
      (Finset.sum_congr rfl fun k _ ↦ by rw [← Real.rpow_mul (hs0 k),
        one_div_mul_cancel hα.ne', Real.rpow_one]).trans hs1, fun i ↦ ?_⟩, logVec_expVec x⟩
    have hsum_eq : (∑ k, ((s k) ^ (1 / α)) ^ α * (expMat A k i) ^ α) =
        ∑ k, s k * Real.exp (α * A k i) := (hpow _ i).trans (Finset.sum_congr rfl fun k _ ↦ by
      rw [← Real.rpow_mul (hs0 k), one_div_mul_cancel hα.ne', Real.rpow_one])
    rw [expVec, hxi i, hsum_eq, Real.rpow_def_of_pos
      (sum_mul_pos_of_simplex hs0 hs1 fun k ↦ Real.exp_pos (α * A k i)), mul_comm]
  · rintro ⟨y, ⟨t, ht0, ht1, hyi⟩, rfl⟩
    refine ⟨fun k ↦ (t k) ^ α, fun k ↦ Real.rpow_nonneg (ht0 k) _, ht1, fun i ↦ ?_⟩
    dsimp only [logVec]; rw [hyi i, hpow t i, Real.log_rpow (sum_mul_pos_of_simplex
      (fun k ↦ Real.rpow_nonneg (ht0 k) _) ht1 fun k ↦ Real.exp_pos (α * A k i))]
theorem sigmaConvexHull_eq_log_phiNegConvexHull_exp {l d : ℕ} (α : ℝ)
    (A : Fin l → Fin d → ℝ) : sigmaConvexHull α A = logVec '' phiNegConvexHull α (expMat A) := by
  have hpow : ∀ (s : Fin l → ℝ) i, ∑ k, s k * (expMat A k i) ^ α =
      ∑ k, s k * Real.exp (α * A k i) := fun s i ↦ Finset.sum_congr rfl fun k _ ↦ by
    rw [expMat, ← Real.exp_mul, mul_comm (A k i) α]
  ext x; constructor
  · rintro ⟨s, hs0, hs1, hxi⟩
    refine ⟨expVec x, ⟨s, hs0, hs1, fun i ↦ ?_⟩, logVec_expVec x⟩
    rw [expVec, hxi i, hpow s i, Real.rpow_def_of_pos
      (sum_mul_pos_of_simplex hs0 hs1 fun k ↦ Real.exp_pos (α * A k i)), mul_comm]
  · rintro ⟨y, ⟨s, hs0, hs1, hyi⟩, rfl⟩
    refine ⟨s, hs0, hs1, fun i ↦ ?_⟩
    dsimp only [logVec]; rw [hyi i, hpow s i, Real.log_rpow
      (sum_mul_pos_of_simplex hs0 hs1 fun k ↦ Real.exp_pos (α * A k i))]
theorem isCompact_sigmaConvexHull {l d : ℕ} {α : ℝ} (hα : α ≠ 0) (A : Fin l → Fin d → ℝ) :
    IsCompact (sigmaConvexHull α A) := by
  rw [sigmaConvexHull_eq_image_convexHull hα]
  refine (((Set.finite_range A).image _).isCompact_convexHull ℝ).image_of_continuousOn fun y hy ↦ ?_
  obtain ⟨s, hs0, hs1, rfl⟩ := (mem_convexHull_image_range_iff_fin (sigmaMap α) A).mp hy
  refine continuousWithinAt_pi.mpr fun i ↦ ?_
  have hc : ContinuousAt (fun p : Fin d → ℝ ↦ (1 / α) * Real.log (p i))
      (∑ k, s k • sigmaMap α (A k)) :=
    continuousAt_const.mul ((continuous_apply i).continuousAt.log (sum_sigmaMap_pos hs0 hs1 i).ne')
  exact hc.continuousWithinAt
theorem isPsiConvex_sigmaConvexHull {l d : ℕ} {α : ℝ} (hα : α ≠ 0) (A : Fin l → Fin d → ℝ) :
    IsPsiConvex α (sigmaConvexHull α A) := by
  rw [isPsiConvex_iff_convex_sigmaMap hα, sigmaConvexHull_eq_preimage_convexHull hα]
  have heq : sigmaMap α '' (sigmaMap α ⁻¹' convexHull ℝ (sigmaMap α '' Set.range A)) =
      convexHull ℝ (sigmaMap α '' Set.range A) := by
    refine subset_antisymm (Set.image_preimage_subset _ _) fun y hy ↦ ?_
    obtain ⟨s, hs0, hs1, rfl⟩ := (mem_convexHull_image_range_iff_fin (sigmaMap α) A).mp hy
    refine ⟨sigmaInvMap α (∑ k, s k • sigmaMap α (A k)), ?_,
      sigmaMap_sigmaInvMap hα (sum_sigmaMap_pos hs0 hs1)⟩
    rw [Set.mem_preimage, sigmaMap_sigmaInvMap hα (sum_sigmaMap_pos hs0 hs1)]
    exact (mem_convexHull_image_range_iff_fin (sigmaMap α) A).mpr ⟨s, hs0, hs1, rfl⟩
  rw [heq]; exact convex_convexHull ℝ _

end KolmPollack

/-! ### Part 5: Tropical Limit Sets and Max-Plus / Min-Plus Convexity -/

section TropicalLimits

theorem tendsto_kpAdd_atTop (a b : ℝ) : Tendsto (fun α ↦ kpAdd α a b) atTop (𝓝 (max a b)) := by
  have hlim : Tendsto (fun α : ℝ ↦ max a b + Real.log 2 / α) atTop (𝓝 (max a b + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    ((eventually_gt_atTop 0).mono fun α hα ↦ (lt_kpAdd_max hα a b).le)
    ((eventually_gt_atTop 0).mono fun α hα ↦ kpAdd_le_max_add hα a b)
theorem tendsto_kpAdd_atBot (a b : ℝ) : Tendsto (fun α ↦ kpAdd α a b) atBot (𝓝 (min a b)) := by
  simpa [kpAdd_neg_param, ← min_neg_neg] using
    ((tendsto_kpAdd_atTop (-a) (-b)).comp tendsto_neg_atBot_atTop).neg

/-- Max-Plus convex hull $Co^{\sigma_\infty}(A)$ with weights in $\mathbb{M}_\infty =
\mathbb{R} \cup \{-\infty\}$. -/
def maxPlusConvexHull {l d : ℕ} (A : Fin l → Fin d → ℝ) : Set (Fin d → ℝ) :=
  { x | ∃ t : Fin l → WithBot ℝ, (⨆ k, t k = (0 : WithBot ℝ)) ∧
    ∀ i, (x i : WithBot ℝ) = ⨆ k, t k + (A k i : WithBot ℝ) }
theorem mem_maxPlusConvexHull_iff_maxTropical {l d : ℕ} (A : Fin l → Fin d → ℝ)
    {x : Fin d → ℝ} : x ∈ maxPlusConvexHull A ↔ ∃ w : Fin l → MaxTropical (WithBot ℝ),
      (∑ k, w k = 1) ∧ ∀ i, MaxTropical.trop (x i : WithBot ℝ) =
        ∑ k, w k * MaxTropical.trop (A k i : WithBot ℝ) :=
  ⟨fun ⟨t, ht0, hxi⟩ ↦ ⟨fun k ↦ MaxTropical.trop (t k),
    MaxTropical.untrop_injective (by rw [MaxTropical.untrop_sum]; simpa using ht0),
    fun i ↦ MaxTropical.untrop_injective (by rw [MaxTropical.untrop_sum]; simpa using hxi i)⟩,
   fun ⟨w, hw1, hxi⟩ ↦ ⟨fun k ↦ MaxTropical.untrop (w k),
    by simpa [MaxTropical.untrop_sum] using congrArg MaxTropical.untrop hw1,
    fun i ↦ by simpa [MaxTropical.untrop_sum] using congrArg MaxTropical.untrop (hxi i)⟩⟩

/-- Min-Plus convex hull $Co^{\sigma_{-\infty}}(A)$ with weights in $\mathbb{M}_{-\infty} =
\mathbb{R} \cup \{+\infty\}$. -/
def minPlusConvexHull {l d : ℕ} (A : Fin l → Fin d → ℝ) : Set (Fin d → ℝ) :=
  { x | ∃ t : Fin l → WithTop ℝ, (⨅ k, t k = (0 : WithTop ℝ)) ∧
    ∀ i, (x i : WithTop ℝ) = ⨅ k, t k + (A k i : WithTop ℝ) }
theorem mem_minPlusConvexHull_iff_minTropical {l d : ℕ} (A : Fin l → Fin d → ℝ)
    {x : Fin d → ℝ} : x ∈ minPlusConvexHull A ↔ ∃ w : Fin l → MinTropical (WithTop ℝ),
      (∑ k, w k = 1) ∧ ∀ i, MinTropical.trop (x i : WithTop ℝ) =
        ∑ k, w k * MinTropical.trop (A k i : WithTop ℝ) :=
  ⟨fun ⟨t, ht0, hxi⟩ ↦ ⟨fun k ↦ MinTropical.trop (t k),
    MinTropical.untrop_injective (by rw [MinTropical.untrop_sum]; simpa using ht0),
    fun i ↦ MinTropical.untrop_injective (by rw [MinTropical.untrop_sum]; simpa using hxi i)⟩,
   fun ⟨w, hw1, hxi⟩ ↦ ⟨fun k ↦ MinTropical.untrop (w k),
    by simpa [MinTropical.untrop_sum] using congrArg MinTropical.untrop hw1,
    fun i ↦ by simpa [MinTropical.untrop_sum] using congrArg MinTropical.untrop (hxi i)⟩⟩

/-- Max-Plus convexity: closure under $(s \otimes x) \vee (t \otimes y)$ for $s, t \le 0$,
$\max(s, t) = 0$. -/
def IsMaxPlusConvex {d : ℕ} (M : Set (Fin d → ℝ)) : Prop :=
  ∀ ⦃x : Fin d → ℝ⦄, x ∈ M → ∀ ⦃y : Fin d → ℝ⦄, y ∈ M →
    ∀ ⦃s t : ℝ⦄, s ≤ 0 → t ≤ 0 → max s t = 0 → (fun i ↦ max (s + x i) (t + y i)) ∈ M
/-- Min-Plus convexity: closure under $(s \otimes x) \wedge (t \otimes y)$ for $s, t \ge 0$,
$\min(s, t) = 0$. -/
def IsMinPlusConvex {d : ℕ} (M : Set (Fin d → ℝ)) : Prop :=
  ∀ ⦃x : Fin d → ℝ⦄, x ∈ M → ∀ ⦃y : Fin d → ℝ⦄, y ∈ M →
    ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → min s t = 0 → (fun i ↦ min (s + x i) (t + y i)) ∈ M
theorem isMaxPlusConvex_iff_isBConvex_exp {d : ℕ} (M : Set (Fin d → ℝ)) :
    IsMaxPlusConvex M ↔ IsBConvex (expVec '' M) := by
  have hexp_mono : Monotone Real.exp := fun _ _ h ↦ Real.exp_le_exp.mpr h
  constructor
  · rintro hM _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ u v hu hv huv
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hv1 : v = 1 := by simpa [hv] using huv
      subst hv1; exact ⟨y, hy, by ext i; simp [expVec, (Real.exp_pos _).le]⟩
    rcases eq_or_lt_of_le hv with rfl | hv_pos
    · have hu1 : u = 1 := by simpa [hu] using huv
      subst hu1; exact ⟨x, hx, by ext i; simp [expVec, (Real.exp_pos _).le]⟩
    let s := Real.log u; let t := Real.log v
    have hs := Real.log_nonpos hu (huv ▸ le_max_left u v)
    have ht := Real.log_nonpos hv (huv ▸ le_max_right u v)
    refine ⟨fun i ↦ max (s + x i) (t + y i), hM hx hy hs ht (by
      rcases max_eq_iff.mp huv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [s, t, hs, ht]), ?_⟩
    ext i; simp only [expVec, hexp_mono.map_max, Real.exp_add]
    rw [Real.exp_log hu_pos, Real.exp_log hv_pos]
  · intro hB x hx y hy s t _ _ hst
    obtain ⟨z, hz, hzeq⟩ := hB ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (Real.exp_pos s).le (Real.exp_pos t).le
      (by rw [← hexp_mono.map_max, hst, Real.exp_zero])
    rwa [show (fun i ↦ max (s + x i) (t + y i)) = z by ext i; have hi := congrFun hzeq i; simp only
      [expVec, ← Real.exp_add, ← hexp_mono.map_max] at hi; exact Real.exp_injective hi.symm]
theorem isMinPlusConvex_iff_isInvBConvex_exp {d : ℕ} (M : Set (Fin d → ℝ)) :
    IsMinPlusConvex M ↔ IsInvBConvex (expVec '' M) := by
  have hexp_mono : Monotone Real.exp := fun _ _ h ↦ Real.exp_le_exp.mpr h
  constructor
  · rintro hM _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ u v hu hv huv
    let s := Real.log u; let t := Real.log v
    have hs := Real.log_nonneg hu; have ht := Real.log_nonneg hv
    refine ⟨fun i ↦ min (s + x i) (t + y i), hM hx hy hs ht (by
      rcases min_eq_iff.mp huv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [s, t, hs, ht]), ?_⟩
    ext i; simp only [expVec, hexp_mono.map_min, Real.exp_add]
    rw [Real.exp_log (zero_lt_one.trans_le hu), Real.exp_log (zero_lt_one.trans_le hv)]
  · intro hB x hx y hy s t hs ht hst
    obtain ⟨z, hz, hzeq⟩ := hB ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (Real.one_le_exp hs) (Real.one_le_exp ht)
      (by rw [← hexp_mono.map_min, hst, Real.exp_zero])
    rwa [show (fun i ↦ min (s + x i) (t + y i)) = z by ext i; have hi := congrFun hzeq i; simp only
      [expVec, ← Real.exp_add, ← hexp_mono.map_min] at hi; exact Real.exp_injective hi.symm]

private noncomputable def expBot : WithBot ℝ → ℝ | ⊥ => 0 | (r : ℝ) => Real.exp r
@[simp] private lemma expBot_bot : expBot ⊥ = 0 := rfl
@[simp] private lemma expBot_coe (r : ℝ) : expBot (r : WithBot ℝ) = Real.exp r := rfl
private lemma expBot_strictMono : StrictMono expBot := fun a b hab ↦ by
  cases a using WithBot.recBotCoe with
  | bot => cases b using WithBot.recBotCoe with
    | bot => exact absurd hab (lt_irrefl _)
    | coe b => simp only [expBot_bot, expBot_coe]; exact Real.exp_pos b
  | coe a => cases b using WithBot.recBotCoe with
    | bot => exact absurd hab (not_lt_of_ge bot_le)
    | coe b => simp [WithBot.coe_lt_coe.mp hab]
private lemma expBot_add (t : WithBot ℝ) (a : ℝ) :
    expBot (t + (a : WithBot ℝ)) = expBot t * Real.exp a := by
  cases t using WithBot.recBotCoe <;> simp [← WithBot.coe_add, Real.exp_add]

theorem maxPlusConvexHull_eq_log_bConvexHull_exp {l d : ℕ} (hl : 0 < l)
    (A : Fin l → Fin d → ℝ) : maxPlusConvexHull A = logVec '' bConvexHull (expMat A) := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  ext x; constructor
  · rintro ⟨t, ht0, hxi⟩
    refine ⟨expVec x, (mem_bConvexHull_iff_exists_eq_one hl (expMat A)).mpr ?_, logVec_expVec x⟩
    obtain ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := t)
    refine ⟨fun k ↦ expBot (t k), fun k ↦ ⟨by
      dsimp only; cases t k using WithBot.recBotCoe with
      | bot => exact le_rfl | coe r => exact (Real.exp_pos r).le, by
      have hle := expBot_strictMono.monotone (ht0 ▸ le_ciSup (Set.finite_range t).bddAbove k)
      rwa [← WithBot.coe_zero, expBot_coe, Real.exp_zero] at hle⟩, ⟨k₀, by
      dsimp only; rw [hk₀.trans ht0, ← WithBot.coe_zero, expBot_coe, Real.exp_zero]⟩, fun i ↦ ?_⟩
    obtain ⟨k₁, hk₁⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ t k + (A k i : WithBot ℝ))
    have hmax : expBot (x i : WithBot ℝ) = ⨆ k, expBot (t k) * expMat A k i := by
      refine le_antisymm ?_ (ciSup_le fun k ↦ ?_)
      · rw [hxi i, ← hk₁, expBot_add]
        exact le_ciSup (Set.finite_range fun k ↦ expBot (t k) * expMat A k i).bddAbove k₁
      · dsimp only [expMat]; rw [← expBot_add]; exact expBot_strictMono.monotone
          (hxi i ▸ le_ciSup (Set.finite_range fun k ↦ t k + (A k i : WithBot ℝ)).bddAbove k)
    simpa [expVec, expMat] using hmax
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, hu01, ⟨k₀, hk₀⟩, hyi⟩ := (mem_bConvexHull_iff_exists_eq_one hl (expMat A)).mp hy
    let t : Fin l → WithBot ℝ := fun k ↦ if u k = 0 then ⊥ else (Real.log (u k) : ℝ)
    have hexp_t : ∀ k, expBot (t k) = u k := fun k ↦ by
      dsimp only [t]; split_ifs with hk; · simp [hk]
      · exact (expBot_coe _).trans (Real.exp_log (lt_of_le_of_ne (hu01 k).1 (Ne.symm hk)))
    refine ⟨t, le_antisymm (ciSup_le fun k ↦ by
      dsimp only [t]; split_ifs with hk; · exact bot_le
      · exact WithBot.coe_le_zero.mpr (Real.log_nonpos (hu01 k).1 (hu01 k).2))
      ((by simp [t, hk₀] : t k₀ = (0 : WithBot ℝ)) ▸ le_ciSup (Set.finite_range t).bddAbove k₀),
      fun i ↦ ?_⟩
    have hge : expMat A k₀ i ≤ ⨆ k, u k * expMat A k i := by
      simpa [hk₀] using le_ciSup (Set.finite_range fun k ↦ u k * expMat A k i).bddAbove k₀
    have hy_pos : 0 < y i := lt_of_lt_of_le (Real.exp_pos _) (hyi i ▸ hge)
    apply expBot_strictMono.injective
    obtain ⟨k₁, hk₁⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ t k + (A k i : WithBot ℝ))
    have hrhs : expBot (⨆ k, t k + (A k i : WithBot ℝ)) = y i := by
      rw [← hk₁, expBot_add, hexp_t, hyi i]
      refine le_antisymm (le_ciSup (Set.finite_range fun k ↦ u k * expMat A k i).bddAbove k₁)
        (ciSup_le fun k ↦ ?_)
      have hle := expBot_strictMono.monotone
        (hk₁ ▸ le_ciSup (Set.finite_range (fun j ↦ t j + (A j i : WithBot ℝ))).bddAbove k)
      dsimp only [expMat]; simpa only [expBot_add, hexp_t] using hle
    exact (by simp [logVec, Real.exp_log hy_pos] : expBot (logVec y i : WithBot ℝ) = y i).trans
      hrhs.symm

theorem minPlusConvexHull_eq_log_invBConvexHull_exp {l d : ℕ} (hl : 0 < l)
    (A : Fin l → Fin d → ℝ) : minPlusConvexHull A = logVec '' invBConvexHull (expMat A) := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  have hexp_pos : ∀ k i, 0 < expMat A k i := fun k i ↦ Real.exp_pos _
  ext x; constructor
  · rintro ⟨t, ht0, hxi⟩
    refine ⟨expVec x, (mem_invBConvexHull_iff_exists_withTop hl hexp_pos).mpr ?_, logVec_expVec x⟩
    obtain ⟨k₀, hk₀⟩ := exists_eq_ciInf_of_finite (f := t)
    let s : Fin l → WithTop ℝ := fun k ↦ match t k with | ⊤ => ⊤ | (r : ℝ) => (Real.exp r : ℝ)
    have hs1 : ∀ k, 1 ≤ s k := fun k ↦ by
      cases hk : t k using WithTop.recTopCoe with
      | top => simp [s, hk]
      | coe r => have hle := ht0 ▸ ciInf_le (Set.finite_range t).bddBelow k; rw [hk] at hle
                 simpa [s, hk] using WithTop.coe_le_coe.mpr
                   (Real.one_le_exp (WithTop.coe_nonneg.mp hle))
    refine ⟨s, hs1, le_antisymm ((by simp [s, hk₀.trans ht0] : s k₀ = 1) ▸
      ciInf_le (Set.finite_range s).bddBelow k₀) (le_ciInf hs1), fun i ↦ ?_⟩
    obtain ⟨k₁, hk₁⟩ := exists_eq_ciInf_of_finite (f := fun k ↦ t k + (A k i : WithTop ℝ))
    have hk₁_coe : t k₁ + (A k₁ i : WithTop ℝ) = (x i : WithTop ℝ) := hk₁.trans (hxi i).symm
    have hk₁_ne : t k₁ ≠ ⊤ := fun htop ↦
      WithTop.top_ne_coe (by rwa [htop, WithTop.top_add] at hk₁_coe)
    lift t k₁ to ℝ using hk₁_ne with r₁ hr₁
    have hx_eq : x i = r₁ + A k₁ i := WithTop.coe_eq_coe.mp
      (by simpa [← WithTop.coe_add] using hk₁_coe.symm)
    have hk₁_eq : mulTopReal (s k₁) (expMat A k₁ i) = (Real.exp (x i) : WithTop ℝ) := by
      simp [s, ← hr₁, expMat, ← Real.exp_add, hx_eq]
    simpa [expVec] using (le_antisymm
      (hk₁_eq ▸ ciInf_le (Set.finite_range fun k ↦ mulTopReal (s k) (expMat A k i)).bddBelow k₁)
      (le_ciInf fun k ↦ by cases hk : t k using WithTop.recTopCoe with
        | top => simp [s, hk]
        | coe r =>
          have hle_wt := (hxi i) ▸ ciInf_le (Set.finite_range
            fun j ↦ t j + (A j i : WithTop ℝ)).bddBelow k; rw [hk, ← WithTop.coe_add] at hle_wt
          simpa [s, hk, expMat, ← Real.exp_add] using
            WithTop.coe_le_coe.mpr (Real.exp_le_exp.mpr (WithTop.coe_le_coe.mp hle_wt)))).symm
  · rintro ⟨y, ⟨s, hs1, ⟨k₀, hk₀⟩, hyi⟩, rfl⟩
    have hy_pos : ∀ i, 0 < y i := fun i ↦
      let ⟨k₁, hk₁⟩ := exists_eq_ciInf_of_finite (f := fun k ↦ s k * expMat A k i)
      (hyi i ▸ hk₁ ▸ mul_pos (zero_lt_one.trans_le (hs1 k₁)) (hexp_pos k₁ i))
    let t : Fin l → WithTop ℝ := fun k ↦ (Real.log (s k) : ℝ)
    refine ⟨t, le_antisymm ((by simp [t, hk₀] : t k₀ = 0) ▸
      ciInf_le (Set.finite_range t).bddBelow k₀)
      (le_ciInf fun k ↦ WithTop.coe_nonneg.mpr (Real.log_nonneg (hs1 k))), fun i ↦ ?_⟩
    obtain ⟨k₁, hk₁⟩ := exists_eq_ciInf_of_finite (f := fun k ↦ s k * expMat A k i)
    have hk₁_eq : t k₁ + (A k₁ i : WithTop ℝ) = (Real.log (y i) : WithTop ℝ) := by
      have hlog : Real.log (y i) = Real.log (s k₁) + A k₁ i := by
        rw [hyi i, ← hk₁, Real.log_mul (zero_lt_one.trans_le (hs1 k₁)).ne' (hexp_pos k₁ i).ne',
          expMat, Real.log_exp]
      simpa [t, ← WithTop.coe_add] using congrArg (fun r : ℝ ↦ (r : WithTop ℝ)) hlog.symm
    simpa [logVec] using (le_antisymm
      (hk₁_eq ▸ ciInf_le (Set.finite_range fun k ↦ t k + (A k i : WithTop ℝ)).bddBelow k₁)
      (le_ciInf fun k ↦ by
        have hlog := Real.log_le_log (hy_pos i) (hyi i ▸
          ciInf_le (Set.finite_range (fun j ↦ s j * expMat A j i)).bddBelow k)
        rw [Real.log_mul (zero_lt_one.trans_le (hs1 k)).ne' (hexp_pos k i).ne', expMat,
          Real.log_exp] at hlog
        simpa [t, ← WithTop.coe_add] using WithTop.coe_le_coe.mpr hlog)).symm

private lemma bConvexHull_expMat_pos {l d : ℕ} (hl : 0 < l) (A : Fin l → Fin d → ℝ)
    {y : Fin d → ℝ} (hy : y ∈ bConvexHull (expMat A)) (i : Fin d) : 0 < y i := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  obtain ⟨t, _, ⟨k₀, hk₀⟩, hyi⟩ := (mem_bConvexHull_iff_exists_eq_one hl (expMat A)).mp hy
  have hge : expMat A k₀ i ≤ ⨆ k, t k * expMat A k i := by
    simpa [hk₀] using le_ciSup (Set.finite_range (fun k ↦ t k * expMat A k i)).bddAbove k₀
  exact lt_of_lt_of_le (Real.exp_pos _) (hyi i ▸ hge)
private lemma invBConvexHull_expMat_pos {l d : ℕ} (hl : 0 < l) (A : Fin l → Fin d → ℝ)
    {y : Fin d → ℝ} (hy : y ∈ invBConvexHull (expMat A)) (i : Fin d) : 0 < y i := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  obtain ⟨s, hs1, _, hyi⟩ := hy
  obtain ⟨k₁, hk₁⟩ := exists_eq_ciInf_of_finite (f := fun k ↦ s k * expMat A k i)
  rw [hyi i, ← hk₁]; exact mul_pos (zero_lt_one.trans_le (hs1 k₁)) (Real.exp_pos _)
private lemma image_expVec_logVec {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : ∀ y ∈ S, ∀ i, 0 < y i) : expVec '' (logVec '' S) = S := by
  ext y; constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [expVec_logVec (hS z hz)]
  · intro hy; exact ⟨logVec y, ⟨y, hy, rfl⟩, expVec_logVec (hS y hy)⟩

theorem isMaxPlusConvex_maxPlusConvexHull {l d : ℕ} (hl : 0 < l) (A : Fin l → Fin d → ℝ) :
    IsMaxPlusConvex (maxPlusConvexHull A) := by
  rw [isMaxPlusConvex_iff_isBConvex_exp, maxPlusConvexHull_eq_log_bConvexHull_exp hl,
    image_expVec_logVec fun y hy ↦ bConvexHull_expMat_pos hl A hy]
  exact isBConvex_bConvexHull hl fun k i ↦ (Real.exp_pos _).le
theorem isMinPlusConvex_minPlusConvexHull {l d : ℕ} (hl : 0 < l) (A : Fin l → Fin d → ℝ) :
    IsMinPlusConvex (minPlusConvexHull A) := by
  rw [isMinPlusConvex_iff_isInvBConvex_exp, minPlusConvexHull_eq_log_invBConvexHull_exp hl,
    image_expVec_logVec fun y hy ↦ invBConvexHull_expMat_pos hl A hy]
  exact isInvBConvex_invBConvexHull hl fun k i ↦ (Real.exp_pos _).le

/-- Tropical limit of $\sigma_\alpha$-convex hulls as $\alpha_m \to +\infty$. -/
theorem sigmaConvexHull_isKuratowskiLimit_maxPlus {l d : ℕ} (hl : 0 < l)
    (A : Fin l → Fin d → ℝ) {α : ℕ → ℝ} (hα : Tendsto α atTop atTop) :
    IsKuratowskiLimit (fun m ↦ sigmaConvexHull (α m) A) (maxPlusConvexHull A) := by
  have hT : ∀ᶠ m in atTop, phiConvexHull (α m) (expMat A) = expVec '' sigmaConvexHull (α m) A :=
    (hα.eventually_gt_atTop 0).mono fun m hm ↦ by
      rw [sigmaConvexHull_eq_log_phiConvexHull_exp hm, image_expVec_logVec]
      intro y hy i; rw [phiConvexHull_eq_rpow_of_nonneg (A := expMat A) (α m)
        fun k i ↦ (Real.exp_pos _).le] at hy
      obtain ⟨t, ht0, ht1, hyi⟩ := hy
      exact hyi i ▸ Real.rpow_pos_of_pos (sum_mul_pos_of_simplex
        (fun k ↦ Real.rpow_nonneg (ht0 k) _) ht1
        fun k ↦ Real.rpow_pos_of_pos (Real.exp_pos (A k i)) (α m)) _
  rw [maxPlusConvexHull_eq_log_bConvexHull_exp hl]
  exact isKuratowskiLimit_of_image logVec_expVec hT (fun y hy ↦ continuousAt_pi.mpr fun i ↦
    ((continuous_apply i).continuousAt (x := y)).log (bConvexHull_expMat_pos hl A hy i).ne')
    (fun _ _ _ _ _ _ ↦ continuousAt_pi.mpr fun i ↦
      Real.continuous_exp.continuousAt.comp (continuous_apply i).continuousAt)
    (phiConvexHull_isKuratowskiLimit_bConvexHull hl (fun k i ↦ (Real.exp_pos (A k i)).le) hα)

/-- Tropical limit of $\sigma_\alpha$-convex hulls as $\alpha_m \to -\infty$. -/
theorem sigmaConvexHull_isKuratowskiLimit_minPlus {l d : ℕ} (hl : 0 < l)
    (A : Fin l → Fin d → ℝ) {α : ℕ → ℝ} (hα : Tendsto α atTop atBot) :
    IsKuratowskiLimit (fun m ↦ sigmaConvexHull (α m) A) (minPlusConvexHull A) := by
  have hT : ∀ᶠ m in atTop,
      phiNegConvexHull (α m) (expMat A) = expVec '' sigmaConvexHull (α m) A :=
    (hα.eventually (Iio_mem_atBot 0)).mono fun m _ ↦ by
      rw [sigmaConvexHull_eq_log_phiNegConvexHull_exp, image_expVec_logVec]
      intro y ⟨s, hs0, hs1, hyi⟩ i
      exact hyi i ▸ Real.rpow_pos_of_pos (sum_mul_pos_of_simplex hs0 hs1
        fun k ↦ Real.rpow_pos_of_pos (Real.exp_pos (A k i)) (α m)) _
  rw [minPlusConvexHull_eq_log_invBConvexHull_exp hl]
  exact isKuratowskiLimit_of_image logVec_expVec hT (fun y hy ↦ continuousAt_pi.mpr fun i ↦
    ((continuous_apply i).continuousAt (x := y)).log (invBConvexHull_expMat_pos hl A hy i).ne')
    (fun _ _ _ _ _ _ ↦ continuousAt_pi.mpr fun i ↦
      Real.continuous_exp.continuousAt.comp (continuous_apply i).continuousAt)
    (phiNegConvexHull_isKuratowskiLimit_invBConvexHull hl (fun k i ↦ Real.exp_pos (A k i)) hα)

end TropicalLimits

end Papers.arxiv_2408_08130
