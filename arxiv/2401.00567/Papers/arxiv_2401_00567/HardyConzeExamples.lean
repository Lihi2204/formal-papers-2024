module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: el Houcein el Abdalaoui, Michael Lin, "Mean
   ergodic theorems in $L^r(\mu)$ and $H^r(\mathbb T)$, $0<r<1$", arXiv:2401.00567,
   https://arxiv.org/abs/2401.00567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00567.HardyCircleAux
public import Papers.arxiv_2401_00567.LrDivergence

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Analysis.Complex.Herglotz
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Hardy Coboundary Divergence Examples and Subsequence Remarks (`arXiv:2401.00567`, §3)

Formalizes the almost-everywhere Cesàro convergence remarks and Conze-type divergence
counterexamples for Hardy coboundaries in Section 3 of el Houcein el Abdalaoui and Michael Lin:
- `ae_liminf_norm_cesaroAvg_eq_zero_hardy`: $\liminf_{n\to\infty} \|M_n(T_\alpha)f\| = 0$ with
  bounded subsequences a.e. for $f \in (I - T_\alpha)H^r(\mathbb{T})$ (`Remark 1`).
- `ae_tendsto_cesaroAvg_geom_zero_hardy`: $M_{\lfloor \rho^j \rfloor}(T_\alpha)f \to 0$ a.e. for
  $\rho > 1$ and $f \in (I - T_\alpha)H^r(\mathbb{T})$ (`Remark 2`, `Proposition \ref{rho-powers}`).
- `exists_hardyCoboundary_cesaroAvg_not_ae_convergent`: explicit
  $f \in (I - T_\alpha)H^r(\mathbb{T})$ for all $0 < r < 1$ whose Cesàro averages diverge a.e.
  (`Proposition \ref{Hr-ConzeII}`).
- `exists_hardyCoboundary_half_cesaroAvg_not_ae_convergent`: Conze-Herglotz example
  $f \in (I - T_\alpha)H^r(\mathbb{T})$ for all $0 < r < 1/2$ whose Cesàro averages diverge a.e.
  (`Proposition \ref{Hr-Conze}`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2401_00567

section TransportHelpers

private lemma cesaroAvg_circleRot_eq_rotU_toU {α : ℝ} (n : ℕ) {f : ℝ → ℂ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (t : ℝ) :
    cesaroAvg (circleRot α) n f t = cesaroAvg (rotU α) n (f ∘ fromU) (toU t) := by
  simp only [cesaroAvg_apply, koopman_iterate_apply, Function.comp_apply]
  refine congrArg ((n : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← toU_circleRot_iterate, periodic_comp_fromU_toU hf_per]

private lemma memLr_comp_fromU {r : ℝ} {f : ℝ → ℂ} (hf : MemLr circleMeasure r f) :
    MemLr volume r (f ∘ fromU) := by
  refine ⟨hf.1.comp_measurePreserving measurePreserving_fromU, ?_⟩
  have h : (fun s ↦ ‖(f ∘ fromU) s‖ ^ r) = (fun t ↦ ‖f t‖ ^ r) ∘ fromU := rfl
  rw [h]; exact measurePreserving_fromU.integrable_comp_of_integrable hf.2

private lemma hardyCoboundarySet_to_rotU {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {α : ℝ}
    {f : ℝ → ℂ} (hf : f ∈ hardyCoboundarySet (circleRot α) r) :
    MemLr volume r (f ∘ fromU) ∧ (f ∘ fromU) ∈ coboundarySet (rotU α) volume r := by
  obtain ⟨g, hg_m, hg_per, hg_ae⟩ := mem_hardyCoboundarySet_iff.mp hf
  have hg_lr := hardy_radial_memLr hr0 hg_m.choose_spec.1 hg_m.choose_spec.2.1 hg_m.choose_spec.2.2
  have hTg_m := memCircleHardy_koopman hg_m hg_per α
  have hTg_lr :=
    hardy_radial_memLr hr0 hTg_m.choose_spec.1 hTg_m.choose_spec.2.1 hTg_m.choose_spec.2.2
  have hf_lr : MemLr circleMeasure r f := by
    have hsub := hg_lr.sub hr0 hr1 hTg_lr
    have h_eq : g - koopman (circleRot α) g =ᵐ[circleMeasure] f := by
      filter_upwards [hg_ae] with t ht; exact ht.symm
    exact ⟨hsub.1.congr h_eq, hsub.2.congr (by
      filter_upwards [hg_ae] with t ht; simp only [Pi.sub_apply, ht])⟩
  refine ⟨memLr_comp_fromU hf_lr, mem_coboundarySet_iff.mpr ⟨g ∘ fromU, memLr_comp_fromU hg_lr,
    (measurePreserving_fromU.quasiMeasurePreserving.ae hg_ae).mono fun s hs ↦ ?_⟩⟩
  have hper_s : koopman (circleRot α) g (fromU s) = koopman (rotU α) (g ∘ fromU) s := by
    simp only [koopman_apply, Function.comp_apply]
    rw [← periodic_comp_fromU_toU hg_per (circleRot α (fromU s)), toU_circleRot, toU_fromU]
  simpa only [Function.comp_apply, hper_s] using hs

end TransportHelpers

section CoboundarySubsequenceRemarks

/-- For $0 < r < 1$ and $2\pi$-periodic $f \in (I - T_\alpha)H^r(\mathbb{T})$,
$\liminf_{n \to \infty} \|M_n(T_\alpha)f(e^{it})\| = 0$ (and the sequence of norms admits a
bounded subsequence) almost everywhere (`Remark 1`). -/
theorem ae_liminf_norm_cesaroAvg_eq_zero_hardy {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (α : ℝ) {f : ℝ → ℂ} (hf_per : Function.Periodic f (2 * Real.pi))
    (hcob : f ∈ hardyCoboundarySet (circleRot α) r) :
    ∀ᵐ t ∂circleMeasure,
      Filter.liminf (fun n ↦ ‖cesaroAvg (circleRot α) n f t‖) atTop = 0 ∧
        IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖cesaroAvg (circleRot α) n f t‖) := by
  obtain ⟨hfU_lr, hfU_cob⟩ := hardyCoboundarySet_to_rotU hr0 hr1.le hcob
  have hlim_U := ae_liminf_norm_cesaroAvg_eq_zero (measurePreserving_rotU α) hr0 hr1 hfU_lr hfU_cob
  filter_upwards [ae_pullback_toU hlim_U] with t ht
  simpa only [cesaroAvg_circleRot_eq_rotU_toU _ hf_per t] using ht

/-- For $0 < r < 1$, $\rho > 1$, and $2\pi$-periodic $f \in (I - T_\alpha)H^r(\mathbb{T})$, the
geometric subsequence $M_{\lfloor \rho^j \rfloor}(T_\alpha)f \to 0$ almost everywhere
(`Remark 2`, `Proposition \ref{rho-powers}`). -/
theorem ae_tendsto_cesaroAvg_geom_zero_hardy {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (α : ℝ) {ρ : ℝ} (hρ : 1 < ρ) {f : ℝ → ℂ} (hf_per : Function.Periodic f (2 * Real.pi))
    (hcob : f ∈ hardyCoboundarySet (circleRot α) r) :
    ∀ᵐ t ∂circleMeasure,
      Tendsto (fun j ↦ cesaroAvg (circleRot α) (Nat.floor (ρ ^ j)) f t) atTop (nhds 0) := by
  obtain ⟨_, hfU_cob⟩ := hardyCoboundarySet_to_rotU hr0 hr1.le hcob
  have hlim_U := ae_tendsto_cesaroAvg_geom_zero (measurePreserving_rotU α) hr0 hρ hfU_cob
  filter_upwards [ae_pullback_toU hlim_U] with t ht
  simpa only [cesaroAvg_circleRot_eq_rotU_toU _ hf_per t] using ht

end CoboundarySubsequenceRemarks

section HrConzeII

private lemma exists_convergent_hit_Ico {α : ℝ} {n : ℕ}
    (hq4 : 4 ≤ (α.convergent n).den) (u : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (α.convergent n).den ∧
      0 < (AddCircle.equivIco (1 : ℝ) 0 (((u + (k : ℝ) * α : ℝ) : UnitAddCircle)) : ℝ) ∧
      (AddCircle.equivIco (1 : ℝ) 0 (((u + (k : ℝ) * α : ℝ) : UnitAddCircle)) : ℝ) ≤
        3 / ((α.convergent n).den : ℝ) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let q : ℕ := (α.convergent n).den; let p : ℤ := (α.convergent n).num
  have hq_pos : (0 : ℝ) < q := by positivity
  have hcop : IsCoprime p (q : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [p, q, Int.gcd] using (α.convergent n).reduced)
  obtain ⟨a, b, hab⟩ := hcop
  let m : ℤ := ⌊(1 - u) * (q : ℝ)⌋ + 2; let k₀ : ℤ := (m * a) % (q : ℤ)
  have hq_int : (0 : ℤ) < q := Int.natCast_pos.mpr (by omega)
  have hk₀_nn : 0 ≤ k₀ := Int.emod_nonneg _ hq_int.ne'
  have hk₀_lt : k₀ < q := Int.emod_lt_of_pos _ hq_int
  let k : ℕ := if k₀ = 0 then q else k₀.toNat
  have ⟨hk1, hkq⟩ : 1 ≤ k ∧ k ≤ q := by dsimp only [k]; split_ifs <;> omega
  have hk_mod : (k : ℤ) ≡ k₀ [ZMOD q] := by
    dsimp only [k]; split_ifs with h0
    · rw [h0]; exact Int.modEq_zero_iff_dvd.mpr ⟨1, by ring⟩
    · rw [Int.ofNat_toNat, max_eq_left hk₀_nn]
  have hkp_mod : (k : ℤ) * p ≡ m [ZMOD q] := by
    calc (k : ℤ) * p ≡ k₀ * p [ZMOD q] := hk_mod.mul_right p
      _ ≡ (m * a) * p [ZMOD q] := (Int.mod_modEq (m * a) q).mul_right p
      _ = m * (1 - b * (q : ℤ)) := by linear_combination m * hab
      _ ≡ m * 1 [ZMOD q] := Int.modEq_iff_dvd.mpr ⟨m * b, by ring⟩
      _ = m := mul_one m
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hkp_mod.symm
  have hkp_eq : (k : ℝ) * (p : ℝ) = (m : ℝ) + (t : ℝ) * (q : ℝ) := by
    have : (k : ℤ) * p = m + t * (q : ℤ) := by linarith
    exact_mod_cast this
  have hm_lo : (1 - u) * (q : ℝ) + 1 < (m : ℝ) := by
    have := Int.sub_one_lt_floor ((1 - u) * (q : ℝ)); simp only [m, Int.cast_add, Int.cast_ofNat]
    linarith
  have hm_hi : (m : ℝ) ≤ (1 - u) * (q : ℝ) + 2 := by
    have := Int.floor_le ((1 - u) * (q : ℝ)); simp only [m, Int.cast_add, Int.cast_ofNat]; linarith
  have herr : |α - (p : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
    have h1 := Real.abs_sub_convergent_le α n; rw [Rat.cast_def] at h1
    have hmono : (q : ℝ) ≤ ((α.convergent (n + 1)).den : ℝ) := by
      exact_mod_cast Real.monotone_den_convergent α (Nat.le_succ n)
    refine h1.trans ?_; rw [sq]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hmono hq_pos.le)
  have hk_err : |(k : ℝ) * α - (k : ℝ) * ((p : ℝ) / (q : ℝ))| ≤ 1 / (q : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    calc (k : ℝ) * |α - (p : ℝ) / (q : ℝ)| ≤ (q : ℝ) * (1 / ((q : ℝ) ^ 2)) :=
          mul_le_mul (Nat.cast_le.mpr hkq) herr (abs_nonneg _) hq_pos.le
      _ = 1 / (q : ℝ) := by field_simp
  let y : ℝ := u + (k : ℝ) * α - ((t + 1 : ℤ) : ℝ)
  have hy_eq : y = ((m : ℝ) - (1 - u) * (q : ℝ)) / (q : ℝ) +
      ((k : ℝ) * α - (k : ℝ) * ((p : ℝ) / (q : ℝ))) := by
    have hkp_div : (k : ℝ) * ((p : ℝ) / (q : ℝ)) = ((m : ℝ) + (t : ℝ) * (q : ℝ)) / (q : ℝ) := by
      rw [← mul_div_assoc, hkp_eq]
    dsimp only [y]; rw [hkp_div]; push_cast; field_simp; ring
  have hy_pos : 0 < y := by
    have : 1 / (q : ℝ) < ((m : ℝ) - (1 - u) * (q : ℝ)) / (q : ℝ) :=
      (div_lt_div_iff_of_pos_right hq_pos).mpr (by linarith)
    linarith [(abs_le.mp hk_err).1, hy_eq]
  have hy_le : y ≤ 3 / (q : ℝ) := by
    have : ((m : ℝ) - (1 - u) * (q : ℝ)) / (q : ℝ) ≤ 2 / (q : ℝ) :=
      (div_le_div_iff_of_pos_right hq_pos).mpr (by linarith)
    have h3 : (3 : ℝ) / (q : ℝ) = 2 / (q : ℝ) + 1 / (q : ℝ) := by ring
    linarith [(abs_le.mp hk_err).2, hy_eq]
  have hy_lt1 : y < 1 :=
    lt_of_le_of_lt hy_le (by rw [div_lt_one hq_pos]; exact_mod_cast (by omega : 3 < q))
  have hcoe : ((u + (k : ℝ) * α : ℝ) : UnitAddCircle) = (y : UnitAddCircle) := by
    rw [show u + (k : ℝ) * α = y + ((t + 1 : ℤ) : ℝ) * (1 : ℝ) by simp [y], AddCircle.coe_add,
      ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  refine ⟨k, hk1, hkq, ?_⟩
  rw [hcoe, AddCircle.equivIco_coe_eq (by simp [hy_pos.le, hy_lt1])]; exact ⟨hy_pos, hy_le⟩

/-- For any irrational rotation $\theta(t) = t + 2\pi\alpha$, there exists a $2\pi$-periodic
function $f \in (I - T_\alpha)H^r(\mathbb{T})$ for all $0 < r < 1$ whose Cesàro averages
$M_n(T_\alpha)f$ fail to converge almost everywhere (`Proposition \ref{Hr-ConzeII}`). -/
theorem exists_hardyCoboundary_cesaroAvg_not_ae_convergent {α : ℝ} (hα : Irrational α) :
    ∃ f : ℝ → ℂ, Function.Periodic f (2 * Real.pi) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, MemCircleHardy r f ∧ f ∈ hardyCoboundarySet (circleRot α) r) ∧
      ∀ᵐ t ∂circleMeasure,
        ¬ ∃ L : ℂ, Tendsto (fun n ↦ cesaroAvg (circleRot α) n f t) atTop (nhds L) := by
  let g : ℝ → ℂ := fun t ↦ (1 - Complex.exp ((t : ℂ) * Complex.I))⁻¹
  let f : ℝ → ℂ := g - koopman (circleRot α) g
  have hg_per : Function.Periodic g (2 * Real.pi) := fun t ↦ by
    dsimp only [g]; rw [exp_circle_periodic]
  have hf_per : Function.Periodic f (2 * Real.pi) :=
    hg_per.sub (periodic_koopman_circleRot hg_per α)
  have hf_mem : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      MemCircleHardy r f ∧ f ∈ hardyCoboundarySet (circleRot α) r := by
    intro r hr
    have hg_h : MemCircleHardy r g := one_sub_exp_inv_memCircleHardy hr.1 hr.2
    exact ⟨memCircleHardy_sub hr.2.le hg_h (memCircleHardy_koopman hg_h hg_per α),
      ⟨g, hg_h, hg_per, ae_of_all _ fun _ ↦ rfl⟩⟩
  refine ⟨f, hf_per, hf_mem, ?_⟩
  have hsub_zero := ae_tendsto_cesaroAvg_geom_zero_hardy (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) α (by norm_num : (1 : ℝ) < 2) hf_per (hf_mem _ (by norm_num)).2
  filter_upwards [hsub_zero] with t ht_geom ⟨L, hL⟩
  have ht_2pow :
      Tendsto (fun j : ℕ ↦ cesaroAvg (circleRot α) (2 ^ j) f t) atTop (nhds 0) :=
    ht_geom.congr fun j ↦ by
      rw [show (2 : ℝ) ^ j = ((2 ^ j : ℕ) : ℝ) by norm_cast, Nat.floor_natCast]
  have hL0 : L = 0 := tendsto_nhds_unique
    (hL.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) ht_2pow
  rw [hL0] at hL
  have htel : ∀ n : ℕ, 1 ≤ n →
      cesaroAvg (circleRot α) n f t =
        (n : ℝ)⁻¹ • g t - (n : ℝ)⁻¹ • (koopman (circleRot α))^[n] g t := fun n _ ↦ by
    have hsum : ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t =
        g t - (koopman (circleRot α))^[n] g t := by
      have hstep : ∀ k, (koopman (circleRot α))^[k] f t =
          (koopman (circleRot α))^[k] g t - (koopman (circleRot α))^[k + 1] g t := fun k ↦ by
        simp only [f, koopman_iterate_apply, Pi.sub_apply, koopman_apply,
          Function.iterate_succ_apply']
      simp_rw [hstep]
      rw [Finset.sum_range_sub' (fun k ↦ (koopman (circleRot α))^[k] g t) n,
        Function.iterate_zero_apply]
    simp only [cesaroAvg_apply, hsum, smul_sub]
  have hg_head : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • g t) atTop (nhds 0) := by
    have h1 := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).smul_const (g t)
    rwa [zero_smul] at h1
  have htail :
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (koopman (circleRot α))^[n] g t) atTop (nhds 0) := by
    refine (sub_zero (0 : ℂ) ▸ hg_head.sub hL).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn; rw [htel n hn, sub_sub_cancel]
  have hc_pos : 0 < (1 / (6 * Real.pi) : ℝ) := by positivity
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htail (1 / (6 * Real.pi)) hc_pos
  let u : ℝ := t / (2 * Real.pi)
  let posDists : Finset ℝ :=
    ((Finset.Ico 1 K₀).image fun j : ℕ ↦
      uDist (((u + (j : ℝ) * α : ℝ) : UnitAddCircle))).filter (0 < ·)
  let δ : ℝ := if h : posDists.Nonempty then posDists.min' h else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with hne
    · exact (Finset.mem_filter.mp (Finset.min'_mem posDists hne)).2
    · exact zero_lt_one
  have hq_tend : Tendsto (fun n : ℕ ↦ ((α.convergent n).den : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Real.tendsto_den_convergent hα)
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hq_tend (eventually_ge_atTop (max 7 (4 / δ))))
  have hq7 : 7 ≤ (α.convergent n).den := by
    have h1 : (7 : ℝ) ≤ ((α.convergent n).den : ℝ) := (le_max_left 7 (4 / δ)).trans (hn n le_rfl)
    exact_mod_cast h1
  have hq_d : 4 / δ ≤ ((α.convergent n).den : ℝ) := (le_max_right 7 (4 / δ)).trans (hn n le_rfl)
  obtain ⟨k, hk1, hkq, hy_pos, hy_le⟩ := exists_convergent_hit_Ico (α := α) (n := n) (by omega) u
  let q : ℕ := (α.convergent n).den
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  let s : UnitAddCircle := ((u + (k : ℝ) * α : ℝ) : UnitAddCircle)
  let y : ℝ := (AddCircle.equivIco (1 : ℝ) 0 s : ℝ)
  have hy_lt_half : y < 1 / 2 := by
    have h6 : (6 : ℝ) < q := by exact_mod_cast (by omega : 6 < q)
    calc y ≤ 3 / (q : ℝ) := hy_le
      _ < 1 / 2 := by rw [div_lt_div_iff₀ hq_pos zero_lt_two]; linarith
  have hcoe_y : s = (y : UnitAddCircle) := (AddCircle.coe_equivIco (y := s)).symm
  have huDist_le : uDist s ≤ y := by
    rw [hcoe_y]
    exact (uDist_coe_le y).trans_eq (abs_of_pos hy_pos)
  have huDist_pos : 0 < uDist s := by
    by_contra! hle
    have hnorm0 : ‖1 - (AddCircle.toCircle s : ℂ)‖ ≤ 0 :=
      (norm_one_sub_toCircle_le s).trans (mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le hle)
    have htc1 : AddCircle.toCircle s = 1 :=
      Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)).symm
    have hs0 : s = 0 :=
      AddCircle.injective_toCircle one_ne_zero (htc1.trans AddCircle.toCircle_zero.symm)
    have hy0 : (y : UnitAddCircle) = 0 := hcoe_y.symm.trans hs0
    rw [AddCircle.coe_eq_zero_iff] at hy0
    obtain ⟨m, hm⟩ := hy0
    rw [zsmul_eq_mul, mul_one] at hm
    have hm1 : (1 : ℝ) ≤ m := by
      exact_mod_cast (Int.cast_pos.mp (by linarith [hy_pos] : (0 : ℝ) < m))
    linarith [hy_lt_half]
  have hk_ge_K₀ : K₀ ≤ k := by
    by_contra! hk_lt
    have hmem_pd : uDist s ∈ posDists := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨k, Finset.mem_Ico.mpr ⟨hk1, hk_lt⟩, rfl⟩, huDist_pos⟩
    have hmin_le : δ ≤ uDist s := by
      dsimp only [δ]; rw [dite_eq_left ⟨uDist s, hmem_pd⟩]; exact Finset.min'_le _ _ hmem_pd
    have h3q_lt : 3 / (q : ℝ) < δ := by
      rw [div_lt_iff₀ hq_pos]
      have h4 := (div_le_iff₀ hδ_pos).mp hq_d
      linarith
    linarith [huDist_le, hy_le]
  have htoU_k : toU ((circleRot α)^[k] t) = s := by
    rw [toU_circleRot_iterate, rotU_iterate_apply, toU_def, ← AddCircle.coe_add]
  have hnorm_sub_pos : 0 < ‖1 - Complex.exp (((circleRot α)^[k] t : ℂ) * Complex.I)‖ := by
    rw [← toCircle_toU, htoU_k]
    exact lt_of_lt_of_le (by linarith [huDist_pos]) (four_mul_uDist_le_norm s)
  have hnorm_sub_le : ‖1 - Complex.exp (((circleRot α)^[k] t : ℂ) * Complex.I)‖ ≤
      6 * Real.pi / (q : ℝ) := by
    rw [← toCircle_toU, htoU_k]
    calc ‖1 - (AddCircle.toCircle s : ℂ)‖ ≤ 2 * Real.pi * uDist s := norm_one_sub_toCircle_le s
      _ ≤ 2 * Real.pi * (3 / (q : ℝ)) :=
          mul_le_mul_of_nonneg_left (huDist_le.trans hy_le) Real.two_pi_pos.le
      _ = 6 * Real.pi / (q : ℝ) := by ring
  have hlow : 1 / (6 * Real.pi) ≤ ‖(k : ℝ)⁻¹ • (koopman (circleRot α))^[k] g t‖ := by
    rw [koopman_iterate_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
    simp only [g, norm_inv]
    calc 1 / (6 * Real.pi) = (q : ℝ)⁻¹ * (6 * Real.pi / (q : ℝ))⁻¹ := by
          field_simp [hq_pos.ne', Real.pi_pos.ne']
      _ ≤ (k : ℝ)⁻¹ * ‖1 - Complex.exp (((circleRot α)^[k] t : ℂ) * Complex.I)‖⁻¹ :=
          mul_le_mul (inv_anti₀ hk_pos (Nat.cast_le.mpr hkq))
            (inv_anti₀ hnorm_sub_pos hnorm_sub_le) (by positivity) (by positivity)
  have hsmall := hK₀ k hk_ge_K₀
  rw [dist_zero_right] at hsmall
  linarith

end HrConzeII

section HrConzeHerglotz

private lemma poissonKernel_symm_unit (R : ℝ) (u s : Circle) :
    poissonKernel 0 ((R : ℂ) * (u : ℂ)) (s : ℂ) =
      poissonKernel 0 ((R : ℂ) * (s : ℂ)) (u : ℂ) := by
  simp only [poissonKernel_def, sub_zero]
  have hu2 : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  have hs2 : (s : ℂ).re ^ 2 + (s : ℂ).im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  have hnorm_num : ‖(s : ℂ)‖ ^ 2 - ‖(R : ℂ) * (u : ℂ)‖ ^ 2 =
      ‖(u : ℂ)‖ ^ 2 - ‖(R : ℂ) * (s : ℂ)‖ ^ 2 := by
    simp [Circle.norm_coe]
  have hnorm_den : ‖(s : ℂ) - (R : ℂ) * (u : ℂ)‖ ^ 2 =
      ‖(u : ℂ) - (R : ℂ) * (s : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, ← sq]
    linear_combination hs2 - hu2 - R ^ 2 * (hs2 - hu2)
  rw [hnorm_num, hnorm_den]

private lemma herglotzTransform_re_eq {g : UnitAddCircle → ℝ}
    (hg_meas : Measurable g) (hg_ge1 : ∀ s, 1 ≤ g s) (hg_int : Integrable g volume) :
    let μ : Measure Circle := (volume.withDensity fun s ↦ ENNReal.ofReal (g s)).map
      AddCircle.toCircle
    IsFiniteMeasure μ ∧
    (∀ w ∈ Metric.ball (0 : ℂ) 1,
      (μ.herglotzTransform w).re =
        ∫ s : UnitAddCircle, g s * poissonKernel 0 w (AddCircle.toCircle s : ℂ)) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) 1, 1 ≤ (μ.herglotzTransform w).re) := by
  let ν : Measure UnitAddCircle := volume.withDensity fun s ↦ ENNReal.ofReal (g s)
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hg_int.hasFiniteIntegral
  let μ : Measure Circle := ν.map AddCircle.toCircle
  have hμ_fin : IsFiniteMeasure μ := Measure.isFiniteMeasure_map ν AddCircle.toCircle
  have hvol_haar : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  have hre : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (μ.herglotzTransform w).re =
        ∫ s : UnitAddCircle, g s * poissonKernel 0 w (AddCircle.toCircle s : ℂ) := by
    intro w hw
    have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hne : ∀ z : Circle, (z : ℂ) - w ≠ 0 := fun z h0 ↦ by
      have hz : (z : ℂ) = w := sub_eq_zero.mp h0
      have hn := congrArg norm hz
      rw [Circle.norm_coe] at hn
      linarith
    let k : Circle → ℂ := fun z ↦ ((z : ℂ) + w) / ((z : ℂ) - w)
    have hk_cont : Continuous k :=
      (continuous_subtype_val.add continuous_const).div
        (continuous_subtype_val.sub continuous_const) hne
    have hk_int : Integrable k μ :=
      hk_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [Measure.herglotzTransform_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hk_int]
    have hre_pk : (fun z : Circle ↦ Complex.reCLM (k z)) =
        fun z : Circle ↦ poissonKernel 0 w (z : ℂ) := by
      ext z
      rw [Complex.reCLM_apply, poissonKernel_eq_re_herglotzRieszKernel]
      simp [k, herglotzRieszKernel_def]
    rw [hre_pk]
    have hpk_cont : Continuous fun z : Circle ↦ poissonKernel 0 w (z : ℂ) :=
      (TauCeti.continuousOn_poissonKernel (c := 0) (w := w) (s := sphere 0 1) fun h ↦
        hw_norm.ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous continuous_subtype_val
        fun z ↦ by rw [mem_sphere_zero_iff_norm, Circle.norm_coe]
    rw [integral_map AddCircle.continuous_toCircle.aemeasurable hpk_cont.aestronglyMeasurable]
    dsimp only [ν]
    rw [integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    change (ENNReal.ofReal (g s)).toReal • poissonKernel 0 w (AddCircle.toCircle s : ℂ) =
      g s * poissonKernel 0 w (AddCircle.toCircle s : ℂ)
    rw [ENNReal.toReal_ofReal (by linarith [hg_ge1 s]), smul_eq_mul, mul_comm]
  refine ⟨hμ_fin, hre, fun w hw ↦ ?_⟩
  rw [hre w hw]
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hpk_cont : Continuous fun s : UnitAddCircle ↦ poissonKernel 0 w (AddCircle.toCircle s : ℂ) :=
    (TauCeti.continuousOn_poissonKernel (c := 0) (w := w) (s := sphere 0 1) fun h ↦
      hw_norm.ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous
      (continuous_subtype_val.comp AddCircle.continuous_toCircle) fun _ ↦ by
        rw [mem_sphere_zero_iff_norm, Circle.norm_coe]
  have hpk_int : Integrable
      (fun s : UnitAddCircle ↦ poissonKernel 0 w (AddCircle.toCircle s : ℂ)) volume :=
    hpk_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨M_p, hMp⟩ := isCompact_univ.exists_bound_of_continuousOn hpk_cont.continuousOn
  have hg_pk_int : Integrable
      (fun s : UnitAddCircle ↦ g s * poissonKernel 0 w (AddCircle.toCircle s : ℂ)) volume := by
    refine (hg_int.const_mul (max M_p 0)).mono'
      (hg_meas.aestronglyMeasurable.mul hpk_cont.aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ ?_)
    have hpk_nn : 0 ≤ poissonKernel 0 w (AddCircle.toCircle s : ℂ) :=
      TauCeti.poissonKernel_nonneg (by simpa [Circle.norm_coe] using hw_norm.le)
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hg_ge1 s]) hpk_nn),
      mul_comm (max M_p 0)]
    exact mul_le_mul (by linarith [hg_ge1 s])
      ((le_abs_self _).trans ((hMp s (mem_univ s)).trans (le_max_left _ _)))
      hpk_nn (by linarith [hg_ge1 s])
  have hpk_int1 : ∫ s : UnitAddCircle, poissonKernel 0 w (AddCircle.toCircle s : ℂ) = 1 := by
    rw [hvol_haar]
    have h1 := AddCircle.integral_haarAddCircle_comp_toCircle (T := (1 : ℝ))
      (poissonKernel 0 w) 0 1
    simp only [Complex.ofReal_one, one_mul, add_zero] at h1
    rw [h1]
    exact TauCeti.circleAverage_poissonKernel (by simpa using hw)
  refine hpk_int1.symm.trans_le (integral_mono hpk_int hg_pk_int fun s ↦ ?_)
  have hpk_nn : 0 ≤ poissonKernel 0 w (AddCircle.toCircle s : ℂ) :=
    TauCeti.poissonKernel_nonneg (by simpa [Circle.norm_coe] using hw_norm.le)
  exact le_mul_of_one_le_left hpk_nn (hg_ge1 s)

private lemma herglotzTransform_inHardySpace (μ : Measure Circle) [IsFiniteMeasure μ]
    (hre : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 ≤ (μ.herglotzTransform w).re)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Complex.InHardySpace β μ.herglotzTransform := by
  let G : ℂ → ℂ := μ.herglotzTransform
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
    Measure.differentiableOn_herglotzTransform μ
  have hG_slit : ∀ w ∈ Metric.ball (0 : ℂ) 1, G w ∈ Complex.slitPlane := fun w hw ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [hre w hw]))
  let H : ℂ → ℂ := fun w ↦ Complex.exp ((β : ℂ) * Complex.log (G w))
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 1) :=
    ((hG_diff.clog hG_slit).const_mul (β : ℂ)).cexp
  let c₀ : ℝ := Real.cos (β * (Real.pi / 2))
  have hc₀_pos : 0 < c₀ := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos],
    by nlinarith [Real.pi_pos]⟩
  have hpt_bd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖G w‖ ^ β ≤ c₀⁻¹ * (H w).re := fun w hw ↦ by
    have hGz_re : 0 < (G w).re := by linarith [hre w hw]
    have hGz_ne : G w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hGz_re; exact hGz_re.false
    have harg : |(G w).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hGz_re)
    have hH_re : (H w).re = ‖G w‖ ^ β * Real.cos (β * (G w).arg) := by
      dsimp only [H]
      rw [Complex.exp_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.log_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.log_im, mul_comm β (Real.log ‖G w‖),
        ← Real.rpow_def_of_pos (norm_pos_iff.mpr hGz_ne)]
    have hcos_le : c₀ ≤ Real.cos (β * (G w).arg) := by
      rw [← Real.cos_abs (β * (G w).arg)]
      refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ ?_
      · exact ⟨abs_nonneg _,
          by rw [abs_mul, abs_of_pos hβ0]; nlinarith [Real.pi_pos]⟩
      · exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      · rw [abs_mul, abs_of_pos hβ0]; exact mul_le_mul_of_nonneg_left harg.le hβ0.le
    rw [hH_re, le_inv_mul_iff₀ hc₀_pos]
    exact (mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_left hcos_le (Real.rpow_nonneg (norm_nonneg _) _))
  let C : ℝ := 2 * Real.pi * (c₀⁻¹ * (H 0).re)
  have hH0_nn : 0 ≤ c₀⁻¹ * (H 0).re :=
    le_trans (Real.rpow_nonneg (norm_nonneg _) _) (hpt_bd 0 (mem_ball_self zero_lt_one))
  have hC0 : 0 ≤ C := mul_nonneg Real.two_pi_pos.le hH0_nn
  refine (Complex.inHardySpace_iff_exists_bound hβ0).mpr ⟨C, hC0, fun ρ hρ ↦ ?_⟩
  have hH_dc : DiffContOnCl ℂ H (Metric.ball 0 ρ) :=
    (hH_diff.mono (by
      rw [closure_ball 0 hρ.1.ne']; exact Metric.closedBall_subset_ball hρ.2)).diffContOnCl
  have havg_H : Real.circleAverage H 0 ρ = H 0 := by
    rw [← abs_of_pos hρ.1] at hH_dc; exact hH_dc.circleAverage
  have havg_re : Real.circleAverage (fun w ↦ (H w).re) 0 ρ = (H 0).re := by
    have hci : CircleIntegrable H 0 ρ := by
      refine (hH_dc.continuousOn.mono ?_).circleIntegrable'
      rw [abs_of_pos hρ.1, closure_ball 0 hρ.1.ne']; exact sphere_subset_closedBall
    have hcomm := Complex.reCLM.circleAverage_comp_comm hci
    rw [havg_H] at hcomm
    simpa only [Function.comp_def, Complex.reCLM_apply] using hcomm
  have hcont_G : Continuous fun t : ℝ ↦ ‖G (circleMap 0 ρ t)‖ ^ β := by
    have hball : ∀ t : ℝ, circleMap 0 ρ t ∈ Metric.ball (0 : ℂ) 1 := fun t ↦ by
      rw [circleMap_zero, mem_ball_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ.2
    exact ((hG_diff.continuousOn.comp_continuous (by fun_prop) hball).norm).rpow_const
      fun _ ↦ Or.inr hβ0.le
  have hcont_Hre : Continuous fun t : ℝ ↦ c₀⁻¹ * (H (circleMap 0 ρ t)).re := by
    have hball : ∀ t : ℝ, circleMap 0 ρ t ∈ Metric.ball (0 : ℂ) 1 := fun t ↦ by
      rw [circleMap_zero, mem_ball_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ.2
    exact continuous_const.mul
      (Complex.continuous_re.comp (hH_diff.continuousOn.comp_continuous (by fun_prop) hball))
  have hint_le : ∫ t in (0 : ℝ)..(2 * Real.pi), ‖G (circleMap 0 ρ t)‖ ^ β ≤ C := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
      (hcont_G.intervalIntegrable 0 (2 * Real.pi))
      (hcont_Hre.intervalIntegrable 0 (2 * Real.pi)) fun t _ ↦ by
        refine hpt_bd _ ?_
        rw [circleMap_zero, mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ.2
    have hre_int : ∫ t in (0 : ℝ)..(2 * Real.pi), c₀⁻¹ * (H (circleMap 0 ρ t)).re = C := by
      rw [intervalIntegral.integral_const_mul]
      have h1 := havg_re
      rw [Real.circleAverage_def, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ Real.two_pi_pos.ne'] at h1
      dsimp only [C]; rw [h1]; ring
    exact hmono.trans_eq hre_int
  rw [← ENNReal.ofReal_le_ofReal_iff hC0, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ofReal_integral_eq_lintegral_ofReal hcont_G.integrableOn_Ioc
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hint_le
  refine (lintegral_mono fun t ↦ ?_).trans hint_le
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hβ0.le, ofReal_norm]

private lemma ae_re_radial_lim_eq_g {g : UnitAddCircle → ℝ} (hg_meas : Measurable g)
    (hg_ge1 : ∀ s, 1 ≤ g s) (hg_int : Integrable g volume) {G : ℂ → ℂ}
    (hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1))
    (hG_re : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (G w).re = ∫ s : UnitAddCircle, g s * poissonKernel 0 w (AddCircle.toCircle s : ℂ))
    {h : ℝ → ℂ} (hh_rad : ∀ᵐ (t : ℝ) ∂circleMeasure,
      Tendsto (fun R : ℝ ↦ G ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (h t))) :
    ∀ᵐ t : ℝ ∂circleMeasure, (h t).re = g (toU t) := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨by rw [← measurePreserving_toU.map_eq, Measure.map_apply measurable_toU MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hvol_haar : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  let ρ : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hρ_mem : ∀ k : ℕ, ρ k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
    have hp : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    exact ⟨sub_pos.mpr ((div_lt_one hp).mpr (by linarith)), sub_lt_self _ (by positivity)⟩
  have hρ_lt1 : Tendsto ρ atTop (nhdsWithin 1 (Set.Iio 1)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun k ↦ (hρ_mem k).2⟩
    simpa [ρ] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  have hcont_G : ∀ k : ℕ, Continuous fun t : ℝ ↦
      (G ((ρ k : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).re := fun k ↦ by
    refine Complex.continuous_re.comp
      (hG_diff.continuousOn.comp_continuous (by fun_prop) fun t ↦ ?_)
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_mem k).1.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (hρ_mem k).2
  have h_re_aemeas : AEMeasurable (fun t : ℝ ↦ (h t).re) circleMeasure := by
    have h_lim : ∀ᵐ (t : ℝ) ∂circleMeasure,
        Tendsto (fun k ↦ (G ((ρ k : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).re)
          atTop (nhds ((h t).re)) := by
      filter_upwards [hh_rad] with t ht
      exact (Complex.continuous_re.tendsto (h t)).comp (ht.comp hρ_lt1)
    exact (aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (hcont_G k).aestronglyMeasurable) h_lim).aemeasurable
  let htoCircle_bij : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have hlint_lt : ∀ ε : ℝ, 0 < ε →
      ∫⁻ t : ℝ, ENNReal.ofReal |(h t).re - g (toU t)| ∂circleMeasure ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨φ, hφ_int_le, _⟩ :=
      hg_int.exists_boundedContinuous_integral_sub_le (half_pos hε)
    have hφ_int : Integrable (fun s : UnitAddCircle ↦ φ s) volume :=
      φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let ψ : ℂ → ℝ := fun z ↦ if hz : ‖z‖ = 1
      then φ (htoCircle_bij.symm ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩) else 0
    have hψ_cont : ContinuousOn ψ (sphere (0 : ℂ) 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hsub : (sphere (0 : ℂ) 1).domRestrict ψ =
          fun z : sphere (0 : ℂ) 1 ↦ φ (htoCircle_bij.symm
            ⟨z.1, mem_sphere_zero_iff_norm.mpr (mem_sphere_zero_iff_norm.mp z.2)⟩) := by
        ext z
        rw [Set.domRestrict_apply]
        dsimp only [ψ]
        exact dite_eq_left (mem_sphere_zero_iff_norm.mp z.2)
      rw [hsub]
      exact φ.continuous.comp (htoCircle_bij.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))
    have hψ_eq : ∀ s : UnitAddCircle, ψ (AddCircle.toCircle s : ℂ) = φ s := fun s ↦ by
      dsimp only [ψ]
      rw [dite_eq_left (Circle.norm_coe _)]
      congr 1
      have hbij : htoCircle_bij s = AddCircle.toCircle s :=
        AddCircle.homeomorphCircle_apply one_ne_zero s
      have hc : (⟨(AddCircle.toCircle s : ℂ),
          mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)⟩ : Circle) = htoCircle_bij s := by
        rw [hbij]; exact Subtype.ext rfl
      rw [hc, htoCircle_bij.symm_apply_apply]
    let Pφ : ℕ → ℝ → ℝ := fun k t ↦
      TauCeti.planarPoissonIntegral ψ 0 1 ((ρ k : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    have hcont_Pφ : ∀ k : ℕ, Continuous (Pφ k) := fun k ↦ by
      have hψ_ci : CircleIntegrable ψ 0 1 :=
        (by simpa using hψ_cont : ContinuousOn ψ (sphere 0 |(1 : ℝ)|)).circleIntegrable'
      refine (TauCeti.harmonicOnNhd_planarPoissonIntegral hψ_ci).continuousOn.comp_continuous
        (by fun_prop) fun t ht ↦ ?_
      rw [mem_sphere_zero_iff_norm, abs_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hρ_mem k).1.le, Complex.norm_exp_ofReal_mul_I, mul_one] at ht
      exact (hρ_mem k).2.ne ht
    have hPφ_eq : ∀ k t, Pφ k t =
        ∫ s : UnitAddCircle, φ s * poissonKernel 0 ((ρ k : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
          (AddCircle.toCircle s : ℂ) := fun k t ↦ by
      dsimp only [Pφ]; rw [TauCeti.planarPoissonIntegral_def]
      have h1 := (AddCircle.integral_haarAddCircle_comp_toCircle (T := (1 : ℝ))
        (poissonKernel 0 ((ρ k : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) • ψ) 0 1).symm
      simp only [Complex.ofReal_one, one_mul, add_zero, ← hvol_haar] at h1
      rw [h1]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      exact (congrArg (poissonKernel 0 ((ρ k : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
        (AddCircle.toCircle s : ℂ) * ·) (hψ_eq s)).trans (mul_comm _ _)
    have hPφ_lim : ∀ t : ℝ, Tendsto (fun k ↦ Pφ k t) atTop (nhds (φ (toU t))) := fun t ↦ by
      let z : ℂ := Complex.exp ((t : ℂ) * Complex.I)
      have hz : z ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]
      have hz_lim : Tendsto (fun k ↦ (ρ k : ℂ) * z) atTop (nhdsWithin z (ball 0 1)) := by
        rw [tendsto_nhdsWithin_iff]; refine ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
        · have h1 := ((Complex.continuous_ofReal.tendsto 1).comp
            (tendsto_nhdsWithin_iff.mp hρ_lt1).1).mul_const z
          simpa using h1
        · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hρ_mem k).1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact (hρ_mem k).2
      have hlim := (TauCeti.tendsto_planarPoissonIntegral (c := 0) (R := 1)
        (by simpa using hψ_cont) (by simpa using hz)).comp (by simpa only [abs_one] using hz_lim)
      have hψ_z : ψ z = φ (toU t) := by
        dsimp only [z]; rw [← toCircle_toU t, hψ_eq (toU t)]
      rwa [hψ_z] at hlim
    have hP_diff_step : ∀ k : ℕ,
        ∫⁻ t : ℝ, ENNReal.ofReal |(G ((ρ k : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).re -
          Pφ k t| ∂circleMeasure ≤ ENNReal.ofReal (ε / 2) := by
      intro k
      let w : UnitAddCircle → ℂ := fun u ↦ (ρ k : ℂ) * (AddCircle.toCircle u : ℂ)
      have hw_ball : ∀ u : UnitAddCircle, w u ∈ Metric.ball (0 : ℂ) 1 := fun u ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hρ_mem k).1.le, Circle.norm_coe, mul_one]; exact (hρ_mem k).2
      have hkern_cont : Continuous fun p : UnitAddCircle × UnitAddCircle ↦
          poissonKernel 0 (w p.1) (AddCircle.toCircle p.2 : ℂ) := by
        have hdiff_ne : ∀ p : UnitAddCircle × UnitAddCircle,
            (AddCircle.toCircle p.2 : ℂ) - w p.1 ≠ 0 := fun p h0 ↦ by
          have heq : (AddCircle.toCircle p.2 : ℂ) = w p.1 := sub_eq_zero.mp h0
          have hn := congrArg norm heq
          rw [Circle.norm_coe, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_mem k).1.le,
            Circle.norm_coe, mul_one] at hn
          linarith [(hρ_mem k).2]
        simp_rw [poissonKernel_def, sub_zero]
        refine Continuous.div ?_ (Continuous.pow (((continuous_subtype_val.comp
          AddCircle.continuous_toCircle).comp continuous_snd).sub
          ((continuous_const.mul (continuous_subtype_val.comp
            AddCircle.continuous_toCircle)).comp continuous_fst)).norm 2) fun p ↦
          pow_ne_zero 2 (norm_ne_zero_iff.mpr (hdiff_ne p))
        exact (((continuous_subtype_val.comp AddCircle.continuous_toCircle).comp
          continuous_snd).norm.pow 2).sub (((continuous_const.mul
            (continuous_subtype_val.comp AddCircle.continuous_toCircle)).comp
              continuous_fst).norm.pow 2)
      have hpt_bound : ∀ t : ℝ,
          ENNReal.ofReal |(G ((ρ k : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).re - Pφ k t| ≤
          ∫⁻ s : UnitAddCircle,
            ENNReal.ofReal (poissonKernel 0 (w (toU t)) (AddCircle.toCircle s : ℂ)) *
              ENNReal.ofReal |g s - φ s| := by
        intro t
        have hw_mem : (ρ k : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hρ_mem k).1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact (hρ_mem k).2
        rw [hG_re _ hw_mem, hPφ_eq k t]
        have hpk_cont : Continuous fun s : UnitAddCircle ↦
            poissonKernel 0 (w (toU t)) (AddCircle.toCircle s : ℂ) :=
          hkern_cont.comp (continuous_const.prodMk continuous_id)
        obtain ⟨Mp, hMp⟩ := isCompact_univ.exists_bound_of_continuousOn hpk_cont.continuousOn
        have hg_pk_int : Integrable (fun s : UnitAddCircle ↦
            g s * poissonKernel 0 (w (toU t)) (AddCircle.toCircle s : ℂ)) volume := by
          refine (hg_int.const_mul (max Mp 0)).mono'
            (hg_meas.aestronglyMeasurable.mul hpk_cont.aestronglyMeasurable)
            (Eventually.of_forall fun s ↦ ?_)
          have hnn := TauCeti.poissonKernel_nonneg (c := 0) (w := w (toU t))
            (z := (AddCircle.toCircle s : ℂ)) (by
              simpa [Circle.norm_coe] using (mem_ball_zero_iff.mp (hw_ball (toU t))).le)
          rw [Real.norm_of_nonneg (mul_nonneg (by linarith [hg_ge1 s]) hnn), mul_comm (max Mp 0)]
          exact mul_le_mul (by linarith [hg_ge1 s])
            ((le_abs_self _).trans ((hMp s (mem_univ s)).trans (le_max_left _ _)))
            hnn (by linarith [hg_ge1 s])
        have hφ_pk_int : Integrable (fun s : UnitAddCircle ↦
            φ s * poissonKernel 0 (w (toU t)) (AddCircle.toCircle s : ℂ)) volume :=
          (φ.continuous.mul hpk_cont).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hsub_int : (∫ s : UnitAddCircle,
              g s * poissonKernel 0 ((ρ k : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
                (AddCircle.toCircle s : ℂ)) -
            (∫ s : UnitAddCircle,
              φ s * poissonKernel 0 ((ρ k : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
                (AddCircle.toCircle s : ℂ)) =
            ∫ s : UnitAddCircle,
              (g s - φ s) * poissonKernel 0 (w (toU t)) (AddCircle.toCircle s : ℂ) := by
          rw [show (ρ k : ℂ) * Complex.exp ((t : ℂ) * Complex.I) = w (toU t) from
            (congrArg ((ρ k : ℂ) * ·) (toCircle_toU t)).symm]
          rw [← integral_sub hg_pk_int hφ_pk_int]
          exact integral_congr_ae (ae_of_all _ fun s ↦ (sub_mul _ _ _).symm)
        have hdiff_pk_int : Integrable (fun s : UnitAddCircle ↦
            poissonKernel 0 (w (toU t)) (AddCircle.toCircle s : ℂ) * |g s - φ s|) volume := by
          refine ((hg_int.sub hφ_int).abs.const_mul (max Mp 0)).mono'
            (hpk_cont.aestronglyMeasurable.mul
              ((hg_meas.sub φ.continuous.measurable).norm.aestronglyMeasurable))
            (Eventually.of_forall fun s ↦ ?_)
          have hnn := TauCeti.poissonKernel_nonneg (c := 0) (w := w (toU t))
            (z := (AddCircle.toCircle s : ℂ)) (by
              simpa [Circle.norm_coe] using (mem_ball_zero_iff.mp (hw_ball (toU t))).le)
          rw [Real.norm_of_nonneg (mul_nonneg hnn (abs_nonneg _))]
          exact mul_le_mul ((le_abs_self _).trans ((hMp s (mem_univ s)).trans (le_max_left _ _)))
            le_rfl (abs_nonneg _) (le_max_right _ _)
        rw [hsub_int]
        have hle_int : |∫ s : UnitAddCircle,
              (g s - φ s) * poissonKernel 0 (w (toU t)) (AddCircle.toCircle s : ℂ)| ≤
            ∫ s : UnitAddCircle,
              poissonKernel 0 (w (toU t)) (AddCircle.toCircle s : ℂ) * |g s - φ s| := by
          refine (abs_integral_le_integral_abs).trans (integral_mono
            ((hg_pk_int.sub hφ_pk_int).congr (ae_of_all _ fun s ↦ (sub_mul _ _ _).symm)).abs
            hdiff_pk_int fun s ↦ ?_)
          have hnn := TauCeti.poissonKernel_nonneg (c := 0) (w := w (toU t))
            (z := (AddCircle.toCircle s : ℂ)) (by
              simpa [Circle.norm_coe] using (mem_ball_zero_iff.mp (hw_ball (toU t))).le)
          rw [abs_mul, abs_of_nonneg hnn, mul_comm]
        refine (ENNReal.ofReal_le_ofReal hle_int).trans_eq ?_
        rw [ofReal_integral_eq_lintegral_ofReal hdiff_pk_int (ae_of_all _ fun s ↦
          mul_nonneg (TauCeti.poissonKernel_nonneg (by
            simpa [Circle.norm_coe, sub_zero] using (mem_ball_zero_iff.mp (hw_ball (toU t))).le))
            (abs_nonneg _))]
        refine lintegral_congr_ae (ae_of_all _ fun s ↦ ?_)
        dsimp only
        rw [ENNReal.ofReal_mul (TauCeti.poissonKernel_nonneg (by
          simpa [Circle.norm_coe, sub_zero] using (mem_ball_zero_iff.mp (hw_ball (toU t))).le))]
      have hl_toU : ∫⁻ t : ℝ, (∫⁻ s : UnitAddCircle,
            ENNReal.ofReal (poissonKernel 0 (w (toU t)) (AddCircle.toCircle s : ℂ)) *
              ENNReal.ofReal |g s - φ s|) ∂circleMeasure =
          ∫⁻ u : UnitAddCircle, ∫⁻ s : UnitAddCircle,
            ENNReal.ofReal (poissonKernel 0 (w u) (AddCircle.toCircle s : ℂ)) *
              ENNReal.ofReal |g s - φ s| := by
        have hF_meas : Measurable fun u : UnitAddCircle ↦ ∫⁻ s : UnitAddCircle,
            ENNReal.ofReal (poissonKernel 0 (w u) (AddCircle.toCircle s : ℂ)) *
              ENNReal.ofReal |g s - φ s| :=
          Measurable.lintegral_prod_right
            ((hkern_cont.measurable.ennreal_ofReal).mul
              ((hg_meas.sub φ.continuous.measurable).norm.ennreal_ofReal.comp measurable_snd))
        have h_map := lintegral_map (μ := circleMeasure) hF_meas measurable_toU
        rw [measurePreserving_toU.map_eq] at h_map
        exact h_map.symm
      have hl_swap : ∫⁻ u : UnitAddCircle, ∫⁻ s : UnitAddCircle,
            ENNReal.ofReal (poissonKernel 0 (w u) (AddCircle.toCircle s : ℂ)) *
              ENNReal.ofReal |g s - φ s| =
          ∫⁻ s : UnitAddCircle, (∫⁻ u : UnitAddCircle,
            ENNReal.ofReal (poissonKernel 0 (w u) (AddCircle.toCircle s : ℂ))) *
              ENNReal.ofReal |g s - φ s| := by
        rw [lintegral_lintegral_swap]
        · refine lintegral_congr_ae (ae_of_all _ fun s ↦ ?_)
          exact lintegral_mul_const _ (hkern_cont.measurable.ennreal_ofReal.comp
            (measurable_id.prodMk measurable_const))
        · exact (hkern_cont.measurable.ennreal_ofReal).mul
            ((hg_meas.sub φ.continuous.measurable).norm.ennreal_ofReal.comp measurable_snd)
            |>.aemeasurable
      have hinner1 : ∀ s : UnitAddCircle, ∫⁻ u : UnitAddCircle,
          ENNReal.ofReal (poissonKernel 0 (w u) (AddCircle.toCircle s : ℂ)) = 1 := fun s ↦ by
        have hsymm : (fun u : UnitAddCircle ↦
            poissonKernel 0 (w u) (AddCircle.toCircle s : ℂ)) =
            fun u : UnitAddCircle ↦ poissonKernel 0 (w s) (AddCircle.toCircle u : ℂ) :=
          funext fun u ↦ poissonKernel_symm_unit (ρ k) (AddCircle.toCircle u) (AddCircle.toCircle s)
        have hcont_s : Continuous fun u : UnitAddCircle ↦
            poissonKernel 0 (w s) (AddCircle.toCircle u : ℂ) :=
          hkern_cont.comp (continuous_const.prodMk continuous_id)
        have hint1 : ∫ u : UnitAddCircle, poissonKernel 0 (w s) (AddCircle.toCircle u : ℂ) = 1 := by
          rw [hvol_haar]
          have h1 := (AddCircle.integral_haarAddCircle_comp_toCircle (T := (1 : ℝ))
            (poissonKernel 0 (w s)) 0 1)
          simp only [Complex.ofReal_one, one_mul, add_zero] at h1
          rw [h1]
          exact TauCeti.circleAverage_poissonKernel (by simpa using hw_ball s)
        have h_eq : (∫⁻ u : UnitAddCircle,
              ENNReal.ofReal (poissonKernel 0 (w u) (AddCircle.toCircle s : ℂ))) =
            ∫⁻ u : UnitAddCircle,
              ENNReal.ofReal (poissonKernel 0 (w s) (AddCircle.toCircle u : ℂ)) :=
          lintegral_congr_ae (ae_of_all _ fun u ↦ congrArg ENNReal.ofReal (congrFun hsymm u))
        rw [h_eq, ← ofReal_integral_eq_lintegral_ofReal
          (hcont_s.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (ae_of_all _ fun u ↦ TauCeti.poissonKernel_nonneg (by
            simpa [Circle.norm_coe, sub_zero] using (mem_ball_zero_iff.mp (hw_ball s)).le)),
          hint1, ENNReal.ofReal_one]
      have hφ_err : ∫⁻ s : UnitAddCircle, ENNReal.ofReal |g s - φ s| ≤ ENNReal.ofReal (ε / 2) := by
        have hsub_abs : Integrable (fun s : UnitAddCircle ↦ |g s - φ s|) volume :=
          (hg_int.sub hφ_int).abs
        rw [← ofReal_integral_eq_lintegral_ofReal hsub_abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hφ_int_le)
      calc ∫⁻ t : ℝ, ENNReal.ofReal |(G ((ρ k : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).re -
              Pφ k t| ∂circleMeasure
          ≤ ∫⁻ t : ℝ, (∫⁻ s : UnitAddCircle,
              ENNReal.ofReal (poissonKernel 0 (w (toU t)) (AddCircle.toCircle s : ℂ)) *
                ENNReal.ofReal |g s - φ s|) ∂circleMeasure := lintegral_mono hpt_bound
        _ = ∫⁻ s : UnitAddCircle, (∫⁻ u : UnitAddCircle,
              ENNReal.ofReal (poissonKernel 0 (w u) (AddCircle.toCircle s : ℂ))) *
                ENNReal.ofReal |g s - φ s| := hl_toU.trans hl_swap
        _ = ∫⁻ s : UnitAddCircle, ENNReal.ofReal |g s - φ s| :=
              lintegral_congr_ae (ae_of_all _ fun s ↦
                (congrArg (· * ENNReal.ofReal |g s - φ s|) (hinner1 s)).trans (one_mul _))
        _ ≤ ENNReal.ofReal (ε / 2) := hφ_err
    have hfatou_step : ∫⁻ t : ℝ, ENNReal.ofReal |(h t).re - φ (toU t)| ∂circleMeasure ≤
        ENNReal.ofReal (ε / 2) := by
      let Φ : ℕ → ℝ → ℝ≥0∞ := fun k t ↦
        ENNReal.ofReal |(G ((ρ k : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).re - Pφ k t|
      have hmeas_Φ : ∀ k, AEMeasurable (Φ k) circleMeasure := fun k ↦
        (ENNReal.continuous_ofReal.comp ((hcont_G k).sub (hcont_Pφ k)).abs).measurable.aemeasurable
      have hlim_Φ : ∀ᵐ t ∂circleMeasure,
          ENNReal.ofReal |(h t).re - φ (toU t)| ≤ Filter.liminf (fun k ↦ Φ k t) atTop := by
        filter_upwards [hh_rad] with t ht
        exact (ENNReal.tendsto_ofReal
          ((((Complex.continuous_re.tendsto (h t)).comp (ht.comp hρ_lt1)).sub
            (hPφ_lim t)).abs)).liminf_eq.ge
      refine (lintegral_mono_ae hlim_Φ).trans ((lintegral_liminf_le' hmeas_Φ).trans ?_)
      exact Filter.liminf_le_of_frequently_le
        ((Eventually.of_forall hP_diff_step).frequently) (by isBoundedDefault)
    have htail_err : ∫⁻ t : ℝ, ENNReal.ofReal |φ (toU t) - g (toU t)| ∂circleMeasure ≤
        ENNReal.ofReal (ε / 2) := by
      have hm : AEMeasurable (fun s : UnitAddCircle ↦ ENNReal.ofReal |φ s - g s|)
          (Measure.map toU circleMeasure) := measurePreserving_toU.map_eq.symm ▸
        ((φ.continuous.measurable.sub hg_meas).norm.ennreal_ofReal).aemeasurable
      have hsub_abs : Integrable (fun s : UnitAddCircle ↦ |φ s - g s|) volume :=
        (hφ_int.sub hg_int).abs
      rw [← lintegral_map' hm measurable_toU.aemeasurable, measurePreserving_toU.map_eq,
        ← ofReal_integral_eq_lintegral_ofReal hsub_abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs, abs_sub_comm] using hφ_int_le)
    calc ∫⁻ t : ℝ, ENNReal.ofReal |(h t).re - g (toU t)| ∂circleMeasure
        ≤ ∫⁻ t : ℝ, (ENNReal.ofReal |(h t).re - φ (toU t)| +
            ENNReal.ofReal |φ (toU t) - g (toU t)|) ∂circleMeasure := by
          refine lintegral_mono fun t ↦ ?_
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
      _ = (∫⁻ t : ℝ, ENNReal.ofReal |(h t).re - φ (toU t)| ∂circleMeasure) +
            (∫⁻ t : ℝ, ENNReal.ofReal |φ (toU t) - g (toU t)| ∂circleMeasure) :=
          lintegral_add_left'
            ((ENNReal.continuous_ofReal.comp continuous_abs).measurable.comp_aemeasurable
              (h_re_aemeas.sub (φ.continuous.measurable.comp measurable_toU).aemeasurable)) _
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          add_le_add hfatou_step htail_err
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have hlint0 : ∫⁻ t : ℝ, ENNReal.ofReal |(h t).re - g (toU t)| ∂circleMeasure = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) zero_le
    rw [zero_add]
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact le_top
    · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      exact (hlint_lt ε.toReal hpos).trans_eq (ENNReal.ofReal_toReal hε_top)
  have hae0 := (lintegral_eq_zero_iff'
    ((ENNReal.continuous_ofReal.comp continuous_abs).measurable.comp_aemeasurable
      (h_re_aemeas.sub (hg_meas.comp measurable_toU).aemeasurable))).mp hlint0
  filter_upwards [hae0] with t ht
  simp only [Function.comp_apply, Pi.zero_apply, ENNReal.ofReal_eq_zero] at ht
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ht)

/-- For any irrational rotation $\theta(t) = t + 2\pi\alpha$, there exists a $2\pi$-periodic
function $f \in (I - T_\alpha)H^r(\mathbb{T})$ for all $0 < r < 1/2$ whose Cesàro averages
$M_n(T_\alpha)f$ fail to converge almost everywhere (`Proposition \ref{Hr-Conze}`). -/
theorem exists_hardyCoboundary_half_cesaroAvg_not_ae_convergent {α : ℝ} (hα : Irrational α) :
    ∃ f : ℝ → ℂ, Function.Periodic f (2 * Real.pi) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2),
        MemCircleHardy r f ∧ f ∈ hardyCoboundarySet (circleRot α) r) ∧
      ∀ᵐ t ∂circleMeasure,
        ¬ ∃ L : ℂ, Tendsto (fun n ↦ cesaroAvg (circleRot α) n f t) atTop (nhds L) := by
  obtain ⟨g₀, hg₀_nn, hg₀_int, hg₀_div⟩ := exists_integrable_rpow_limsup_infinite_irrational hα
  have hvol_haar : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  rw [← hvol_haar] at hg₀_int hg₀_div
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨by rw [← measurePreserving_toU.map_eq, Measure.map_apply measurable_toU MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  let g : UnitAddCircle → ℝ := fun s ↦ 1 + max 0 (hg₀_int.1.mk g₀ s)
  have hg_meas : Measurable g :=
    measurable_const.add (measurable_const.max hg₀_int.1.measurable_mk)
  have hg_ge1 : ∀ s, 1 ≤ g s := fun s ↦ by
    dsimp only [g]; linarith [le_max_left 0 (hg₀_int.1.mk g₀ s)]
  have hg_ae : g =ᵐ[volume] fun s ↦ 1 + g₀ s := by
    filter_upwards [hg₀_int.1.ae_eq_mk] with s hs
    simp only [g, ← hs, max_eq_right (hg₀_nn s)]
  have hg_int : Integrable g volume := ((integrable_const 1).add hg₀_int).congr hg_ae.symm
  let μ : Measure Circle :=
    (volume.withDensity fun s ↦ ENNReal.ofReal (g s)).map AddCircle.toCircle
  obtain ⟨hμ_fin, hG_re, hG_ge1⟩ := herglotzTransform_re_eq hg_meas hg_ge1 hg_int
  let G : ℂ → ℂ := μ.herglotzTransform
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
    Measure.differentiableOn_herglotzTransform μ
  have hG_hardy : ∀ β ∈ Set.Ioo (0 : ℝ) 1, Complex.InHardySpace β G := fun β hβ ↦
    herglotzTransform_inHardySpace μ hG_ge1 hβ.1 hβ.2
  obtain ⟨h, hh_per, hh_rad⟩ := hardy_ae_radial_limit_of (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hG_diff (hG_hardy _ (by norm_num))
  let hsq : ℝ → ℂ := fun t ↦ (h t) ^ 2
  have hhsq_per : Function.Periodic hsq (2 * Real.pi) := fun t ↦ by
    dsimp only [hsq]; rw [hh_per t]
  let f : ℝ → ℂ := hsq - koopman (circleRot α) hsq
  have hf_per : Function.Periodic f (2 * Real.pi) :=
    hhsq_per.sub (periodic_koopman_circleRot hhsq_per α)
  have hf_mem : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2),
      MemCircleHardy r f ∧ f ∈ hardyCoboundarySet (circleRot α) r := by
    intro r hr
    have hr1 : r < 1 := by linarith [hr.2]
    have h2r_mem : 2 * r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hG2_hardy : Complex.InHardySpace r (fun z ↦ (G z) ^ 2) := by
      obtain ⟨C, hC0, hC⟩ := (Complex.inHardySpace_iff_exists_bound h2r_mem.1).mp
        (hG_hardy (2 * r) h2r_mem)
      refine (Complex.inHardySpace_iff_exists_bound hr.1).mpr ⟨C, hC0, fun ρ hρ ↦ ?_⟩
      have heq : (fun t : ℝ ↦ ‖(G (circleMap 0 ρ t)) ^ 2‖ₑ ^ r) =
          fun t : ℝ ↦ ‖G (circleMap 0 ρ t)‖ₑ ^ (2 * r) := by
        ext t; rw [eNorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat, mul_comm]
      simpa only [heq] using hC ρ hρ
    have hhsq_h : MemCircleHardy r hsq := ⟨fun z ↦ (G z) ^ 2, hG_diff.pow 2, hG2_hardy, by
      filter_upwards [hh_rad] with t ht; exact ht.pow 2⟩
    exact ⟨memCircleHardy_sub hr1.le hhsq_h (memCircleHardy_koopman hhsq_h hhsq_per α),
      ⟨hsq, hhsq_h, hhsq_per, ae_of_all _ fun _ ↦ rfl⟩⟩
  refine ⟨f, hf_per, hf_mem, ?_⟩
  have hae_re := ae_re_radial_lim_eq_g hg_meas hg_ge1 hg_int hG_diff hG_re hh_rad
  have hper_eq : ∀ t : ℝ, ((h (t + 2 * Real.pi)).re = g (toU (t + 2 * Real.pi))) ↔
      ((h t).re = g (toU t)) := fun t ↦ by rw [hh_per t, toU_periodic t]
  have hae_re_iter : ∀ᵐ t ∂circleMeasure, ∀ n : ℕ,
      (h ((circleRot α)^[n] t)).re = g (toU ((circleRot α)^[n] t)) :=
    ae_all_iff.mpr fun n ↦ by
      filter_upwards [ae_circleMeasure_add_const_of_periodic hper_eq hae_re
        ((n : ℝ) * (2 * Real.pi * α))] with t ht
      rwa [← koopman_iterate_apply (circleRot α) n h t,
        periodic_koopman_circleRot_iterate_eval hh_per α n t,
        ← koopman_iterate_apply (circleRot α) n toU t,
        periodic_koopman_circleRot_iterate_eval toU_periodic α n t]
  have hae_g_iter : ∀ᵐ t ∂circleMeasure, ∀ n : ℕ,
      g ((rotU α)^[n] (toU t)) = 1 + g₀ ((rotU α)^[n] (toU t)) :=
    ae_pullback_toU (ae_all_iff.mpr fun n ↦
      ((measurePreserving_rotU α).iterate n).quasiMeasurePreserving.ae_eq_comp hg_ae)
  have hae_div : ∀ᵐ t ∂circleMeasure, Filter.limsup (fun n : ℕ ↦
      ENNReal.ofReal ((n : ℝ) ^ (-(1 / 2 : ℝ)) * g₀ ((rotU α)^[n] (toU t)))) atTop = ⊤ := by
    have hrot_eq : rotU α = fun y : UnitAddCircle ↦ y + (α : UnitAddCircle) := funext (rotU_def α)
    filter_upwards [ae_pullback_toU (hg₀_div (1 / 2) (by norm_num))] with t ht
    simpa only [hrot_eq] using ht
  have hsub_zero := ae_tendsto_cesaroAvg_geom_zero_hardy (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1) α (by norm_num : (1 : ℝ) < 2) hf_per (hf_mem _ (by norm_num)).2
  filter_upwards [hae_re_iter, hae_g_iter, hae_div, hsub_zero] with
    t hre_it hg_it hdiv_t ht_geom ⟨L, hL⟩
  have ht_2pow : Tendsto (fun j : ℕ ↦ cesaroAvg (circleRot α) (2 ^ j) f t) atTop (nhds 0) :=
    ht_geom.congr fun j ↦ by
      rw [show (2 : ℝ) ^ j = ((2 ^ j : ℕ) : ℝ) by norm_cast, Nat.floor_natCast]
  have hL0 : L = 0 := tendsto_nhds_unique
    (hL.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) ht_2pow
  rw [hL0] at hL
  have htel : ∀ n : ℕ, 1 ≤ n → cesaroAvg (circleRot α) n f t =
      (n : ℝ)⁻¹ • hsq t - (n : ℝ)⁻¹ • (koopman (circleRot α))^[n] hsq t := fun n _ ↦ by
    have hsum : ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t =
        hsq t - (koopman (circleRot α))^[n] hsq t := by
      have hstep : ∀ k, (koopman (circleRot α))^[k] f t =
          (koopman (circleRot α))^[k] hsq t - (koopman (circleRot α))^[k + 1] hsq t := fun k ↦ by
        simp only [f, koopman_iterate_apply, Pi.sub_apply, koopman_apply,
          Function.iterate_succ_apply']
      simp_rw [hstep]
      rw [Finset.sum_range_sub' (fun k ↦ (koopman (circleRot α))^[k] hsq t) n,
        Function.iterate_zero_apply]
    simp only [cesaroAvg_apply, hsum, smul_sub]
  have hhead : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • hsq t) atTop (nhds 0) := by
    have h1 := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).smul_const
      (hsq t)
    rwa [zero_smul] at h1
  have htail :
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (koopman (circleRot α))^[n] hsq t) atTop (nhds 0) := by
    refine (sub_zero (0 : ℂ) ▸ hhead.sub hL).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn; rw [htel n hn, sub_sub_cancel]
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htail 1 zero_lt_one
  have hfreq : ∃ᶠ n : ℕ in atTop, ENNReal.ofReal (1 : ℝ) <
      ENNReal.ofReal ((n : ℝ) ^ (-(1 / 2 : ℝ)) * g₀ ((rotU α)^[n] (toU t))) :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) (by rw [hdiv_t]; exact ENNReal.ofReal_lt_top)
  obtain ⟨n, hn_gt, hn_ge⟩ := (hfreq.and_eventually (eventually_ge_atTop (max N₀ 1))).exists
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn_ge
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have h1_lt : 1 < (n : ℝ) ^ (-(1 / 2 : ℝ)) * g₀ ((rotU α)^[n] (toU t)) := by
    by_contra! hle; exact hn_gt.not_ge (ENNReal.ofReal_le_ofReal hle)
  have hlt1 : ‖(n : ℝ)⁻¹ • (koopman (circleRot α))^[n] hsq t‖ < 1 := by
    simpa [dist_zero_right] using hN₀ n ((le_max_left N₀ 1).trans hn_ge)
  have hge1 : 1 ≤ ‖(n : ℝ)⁻¹ • (koopman (circleRot α))^[n] hsq t‖ := by
    rw [koopman_iterate_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    have hsq_ge : ((h ((circleRot α)^[n] t)).re) ^ 2 ≤ ‖hsq ((circleRot α)^[n] t)‖ := by
      dsimp only [hsq]; rw [norm_pow]
      exact pow_le_pow_left₀ (by rw [hre_it n]; linarith [hg_ge1 (toU ((circleRot α)^[n] t))])
        (Complex.re_le_norm _) 2
    have hinv_eq : (n : ℝ)⁻¹ = ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hn_pos.le]
      norm_num; exact (Real.rpow_neg_one (n : ℝ)).symm
    have hre_ge : g₀ ((rotU α)^[n] (toU t)) ≤ (h ((circleRot α)^[n] t)).re := by
      rw [hre_it n, toU_circleRot_iterate, hg_it n]; linarith
    calc 1 ≤ ((n : ℝ) ^ (-(1 / 2 : ℝ)) * g₀ ((rotU α)^[n] (toU t))) ^ 2 := by
          nlinarith [Real.rpow_nonneg hn_pos.le (-(1 / 2 : ℝ)), hg₀_nn ((rotU α)^[n] (toU t))]
      _ = (n : ℝ)⁻¹ * (g₀ ((rotU α)^[n] (toU t))) ^ 2 := by rw [mul_pow, ← hinv_eq]
      _ ≤ (n : ℝ)⁻¹ * ((h ((circleRot α)^[n] t)).re) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hg₀_nn _) hre_ge 2)
            (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ‖hsq ((circleRot α)^[n] t)‖ :=
          mul_le_mul_of_nonneg_left hsq_ge (inv_nonneg.mpr hn_pos.le)
  linarith

end HrConzeHerglotz

end Papers.arxiv_2401_00567
