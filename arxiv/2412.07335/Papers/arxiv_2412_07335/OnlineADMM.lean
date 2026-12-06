module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Qu, Lingchen Kong, Linglong Kong,
   Bei Jiang, "Fast Online $L_0$ Elastic Net Subspace Clustering via A Novel Dictionary Update
   Strategy", arXiv:2412.07335, https://arxiv.org/abs/2412.07335, DOI:
   https://doi.org/10.1016/j.patcog.2025.112829. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_07335.ADMMDescent
public import Papers.arxiv_2412_07335.SupportPoints
import Mathlib.Tactic

/-!
# Online ADMM Boundedness, Step Convergence, Theorem 3.1, and Algorithms 3–4

Formalizes Lemma 3.2 (`admmIter_bounded_and_step_tendsto_zero` for all
$\sigma \ge r = \|D^\top D\|_2 + \lambda_2$ when $\lambda_2 > 0$, plus
`erratum6_step_not_tendsto_zero_when_sigma_lt_2r`),
Theorem 3.1 (`admmIter_clusterPt_isKKT_isPStationary_isStrictLocalMin`), and online algorithms OENSC
(Algorithm 4, `oenscStaticRun_sample_convergence`) and OENSC-S (Algorithm 3,
`oenscDynamicRun_sample_convergence`) from Sections 3.1 and 3.3–3.4 and Appendices A.6–A.7 of Qu,
Kong, Kong, and Jiang (`arXiv:2412.07335`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_07335

open scoped BigOperators InnerProductSpace Matrix
open Filter Topology

section BoundednessAndStepConvergence

variable {p m : Type*} [Fintype p] [Fintype m]

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun k => ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma contraction_tendsto_zero {a d : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hrec : ∀ k, a (k + 1) ≤ (1 / 2 : ℝ) * a k + d k) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun eps heps => ?_
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hd (eps / 4) (by positivity)
  have hbound : ∀ n : ℕ, a (K + n) ≤ (1 / 2 : ℝ) ^ n * a K + eps / 2 := fun n => by
    induction n with
    | zero => simp only [Nat.add_zero, pow_zero, one_mul]; linarith
    | succ n ih =>
      have hdK := (abs_lt.mp (by simpa [Real.dist_eq] using hK (K + n) (Nat.le_add_right K n))).2
      have hr := hrec (K + n)
      have hsucc : K + (n + 1) = (K + n) + 1 := by omega
      have hpow : (1 / 2 : ℝ) ^ (n + 1) * a K = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * a K) := by ring
      rw [hsucc]
      linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).mul_const (a K)) (eps / 2) (by positivity)
  refine ⟨K + N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha k)]
  have hkm : k = K + (k - K) := (Nat.add_sub_cancel' (le_trans (Nat.le_add_right K N) hk)).symm
  have h1 := hbound (k - K)
  have h2 : (1 / 2 : ℝ) ^ (k - K) * a K < eps / 2 := by
    have hlt := hN (k - K) (by omega)
    rw [Real.dist_eq, zero_mul, sub_zero] at hlt
    exact lt_of_le_of_lt (le_abs_self _) hlt
  rw [← hkm] at h1
  linarith

private lemma vecNormSq_tendsto_coord {f : ℕ → m → ℝ}
    (hf : Tendsto (fun k => vecNormSq (f k)) atTop (𝓝 0)) (i : m) :
    Tendsto (fun k => |f k i|) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k => (f k i) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf (fun _ => sq_nonneg _)
      (fun k => Finset.single_le_sum (fun j _ => sq_nonneg (f k j)) (Finset.mem_univ i))
  simpa [Real.sqrt_sq_eq_abs] using hsq.sqrt

private lemma hardThreshold_subseq_limit_dichotomy {t : ℝ} {v y : ℕ → ℝ} {vLim yLim : ℝ}
    (hv : Tendsto v atTop (𝓝 vLim)) (hy : Tendsto y atTop (𝓝 yLim))
    (hht : ∀ n, y n = if |v n| ≤ t then 0 else v n) :
    yLim = 0 ∨ yLim = vLim := by
  by_contra hneither; push Not at hneither; rcases hneither with ⟨hne0, hnev⟩
  set eps := min |yLim| |yLim - vLim| / 2
  have heps : 0 < eps := by
    have h1 := abs_pos.mpr hne0; have h2 := abs_pos.mpr (sub_ne_zero.mpr hnev); positivity
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hy eps heps
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hv eps heps
  set N := max N1 N2
  have hyN := hN1 N (le_max_left _ _); have hvN := hN2 N (le_max_right _ _)
  rw [Real.dist_eq] at hyN hvN
  have heps1 : eps < |yLim| := by
    have h1 := abs_pos.mpr hne0; have h2 := min_le_left |yLim| |yLim - vLim|
    dsimp only [eps]; linarith
  have heps2 : 2 * eps ≤ |yLim - vLim| := by
    have h2 := min_le_right |yLim| |yLim - vLim|; dsimp only [eps]; linarith
  by_cases hle : |v N| ≤ t
  · have hy0 : y N = 0 := by rw [hht N, ite_eq_left_iff.mpr fun hn => False.elim (hn hle)]
    rw [hy0, zero_sub, abs_neg] at hyN; linarith
  · have hyv : y N = v N := by rw [hht N, ite_eq_right_iff.mpr fun hp => False.elim (hle hp)]
    rw [hyv, abs_sub_comm] at hyN; linarith [abs_sub_le yLim (v N) vLim]

private lemma y_diff_tendsto_zero_of_spectral [Nonempty m]
    (y v : ℕ → m → ℝ) {t Bv : ℝ} (ht : 0 < t)
    (hy_eq : ∀ k i, y (k + 1) i = if |v k i| ≤ t then 0 else v k i)
    (hv_bd : ∀ k i, |v (k + 1) i| ≤ Bv)
    (hv_diff : Tendsto (fun k => vecNormSq (v (k + 1) - v k)) atTop (𝓝 0))
    (N : ℕ) (mu : Fin N → ℝ) (b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ m))
    (sigma : ℝ) (hmu_le : ∀ j, mu j ≤ sigma) {xMin : m → ℝ}
    (hv_eq_mode : ∀ j, mu j = sigma → ∀ k,
      b.repr (WithLp.toLp 2 (v (k + 1) - xMin)) j = 0)
    (hy_lt_mode : ∀ j, mu j < sigma →
      Tendsto (fun k => b.repr (WithLp.toLp 2 (y (k + 2) - y (k + 1))) j) atTop (𝓝 0)) :
    Tendsto (fun k => vecNormSq (y (k + 2) - y (k + 1))) atTop (𝓝 0) := by
  classical
  by_contra hnot
  obtain ⟨eps, heps, hfreq⟩ : ∃ eps > 0, ∀ K : ℕ,
      ∃ k ≥ K, eps ≤ vecNormSq (y (k + 2) - y (k + 1)) := by
    by_contra h; push Not at h
    exact hnot (Metric.tendsto_atTop.mpr fun e he => let ⟨K, hK⟩ := h e he
      ⟨K, fun k hk => by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (vecNormSq_nonneg _)]; exact hK k hk⟩)
  choose next hnext_ge hnext_eps using fun K => hfreq (max K 1)
  let psi : ℕ → ℕ := Nat.rec (next 1) (fun _ p => next (p + 1))
  have hpsi_ge1 : ∀ n, 1 ≤ psi n := fun n => by
    cases n with
    | zero => exact le_trans (le_max_right 1 1) (hnext_ge 1)
    | succ n => exact le_trans (le_max_right (psi n + 1) 1) (hnext_ge (psi n + 1))
  have hpsi_mono : StrictMono psi := strictMono_nat_of_lt_succ fun n => by
    change psi n < next (psi n + 1)
    exact lt_of_lt_of_le (Nat.lt_succ_self _)
      (le_trans (le_max_left _ 1) (hnext_ge (psi n + 1)))
  have hpsi_eps : ∀ n, eps ≤ vecNormSq (y (psi n + 2) - y (psi n + 1)) := fun n => by
    cases n with
    | zero => exact hnext_eps 1
    | succ n => exact hnext_eps (psi n + 1)
  have hy_bd : ∀ k i, |y (k + 2) i| ≤ Bv := fun k i => by
    rw [hy_eq]; split_ifs
    · rw [abs_zero]; exact le_trans (abs_nonneg _) (hv_bd k i)
    · exact hv_bd k i
  let box : Set (m → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-Bv) Bv
  have hcomp : IsCompact (box ×ˢ box ×ˢ box) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod
      ((isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc))
  obtain ⟨⟨y1Lim, y0Lim, vLim⟩, _, chi, hchi_mono, hchi_tend⟩ := hcomp.tendsto_subseq
    (x := fun n => (y (psi n + 2), y (psi n + 1), v (psi n + 1))) fun n => by
      refine ⟨fun i _ => abs_le.mp (hy_bd (psi n) i),
        fun i _ => abs_le.mp ?_, fun i _ => abs_le.mp (hv_bd (psi n) i)⟩
      obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp (hpsi_ge1 n))
      rw [Nat.succ_eq_add_one] at hs
      rw [hs]; exact hy_bd s i
  let phi : ℕ → ℕ := psi ∘ chi
  have hphi_ge1 : ∀ n, 1 ≤ phi n := fun n => hpsi_ge1 (chi n)
  have hphi_tend : Tendsto phi atTop atTop := (hpsi_mono.comp hchi_mono).tendsto_atTop
  have hy1_tend : Tendsto (fun n => y (phi n + 2)) atTop (𝓝 y1Lim) :=
    (continuous_fst.tendsto _).comp hchi_tend
  have hy0_tend : Tendsto (fun n => y (phi n + 1)) atTop (𝓝 y0Lim) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hchi_tend
  have hv1_tend : Tendsto (fun n => v (phi n + 1)) atTop (𝓝 vLim) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hchi_tend
  have hv0_tend : Tendsto (fun n => v (phi n)) atTop (𝓝 vLim) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have hcoord : Tendsto (fun k => v (k + 1) i - v k i) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (vecNormSq_tendsto_coord hv_diff i)
    simpa using ((tendsto_pi_nhds.mp hv1_tend) i).sub (hcoord.comp hphi_tend)
  have hlim_ne : y1Lim ≠ y0Lim := by
    intro heq
    have hns_tend : Tendsto (fun n => vecNormSq (y (phi n + 2) - y (phi n + 1))) atTop
        (𝓝 (vecNormSq (y1Lim - y0Lim))) := by
      simp only [vecNormSq_def, Pi.sub_apply]
      exact tendsto_finset_sum_nhds Finset.univ fun i _ =>
        (((tendsto_pi_nhds.mp hy1_tend) i).sub ((tendsto_pi_nhds.mp hy0_tend) i)).pow 2
    rw [heq, sub_self, vecNormSq_zero] at hns_tend
    have hge : eps ≤ 0 := ge_of_tendsto hns_tend
      (Filter.Eventually.of_forall fun n => hpsi_eps (chi n))
    linarith
  have hmode_cont : ∀ j : Fin N, Continuous (fun w : m → ℝ => b.repr (WithLp.toLp 2 w) j) := by
    intro j
    let Lf : (m → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun w => b.repr (WithLp.toLp 2 w) j
        map_add' := fun a c => by
          have hadd : WithLp.toLp 2 (a + c) = WithLp.toLp 2 a + WithLp.toLp 2 c := by ext i; rfl
          rw [hadd, map_add]; rfl
        map_smul' := fun c a => by
          have hsm : WithLp.toLp 2 (c • a) = c • WithLp.toLp 2 a := by ext i; rfl
          rw [hsm, map_smul]; rfl }
    exact Lf.continuous_of_finiteDimensional
  have horth : ∀ k : ℕ, vecInner (y1Lim - y0Lim) (v (k + 1) - vLim) = 0 := by
    intro k
    have hinner_eq : vecInner (y1Lim - y0Lim) (v (k + 1) - vLim) =
        ∑ j : Fin N, b.repr (WithLp.toLp 2 (y1Lim - y0Lim)) j *
          b.repr (WithLp.toLp 2 (v (k + 1) - vLim)) j := by
      have h1 : vecInner (y1Lim - y0Lim) (v (k + 1) - vLim) =
          ⟪WithLp.toLp 2 (y1Lim - y0Lim), WithLp.toLp 2 (v (k + 1) - vLim)⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [vecInner_def, dotProduct, mul_comm]
      rw [h1, ← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [hinner_eq]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases lt_trichotomy (mu j) sigma with hlt | heq | hgt
    · have hsub_tend := ((hmode_cont j).tendsto _).comp (hy1_tend.sub hy0_tend)
      have hmode0 := tendsto_nhds_unique hsub_tend ((hy_lt_mode j hlt).comp hphi_tend)
      rw [hmode0, zero_mul]
    · have hvlim0 : b.repr (WithLp.toLp 2 (vLim - xMin)) j = 0 :=
        tendsto_nhds_unique
          (((hmode_cont j).comp (continuous_id.sub continuous_const)).tendsto _ |>.comp hv1_tend)
          (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n =>
            (hv_eq_mode j heq (phi n)).symm))
      have hdiff_mode : b.repr (WithLp.toLp 2 (v (k + 1) - vLim)) j =
          b.repr (WithLp.toLp 2 (v (k + 1) - xMin)) j -
            b.repr (WithLp.toLp 2 (vLim - xMin)) j := by
        have hvsub : WithLp.toLp 2 (v (k + 1) - vLim) =
            WithLp.toLp 2 (v (k + 1) - xMin) - WithLp.toLp 2 (vLim - xMin) := by
          ext i; simp
        rw [hvsub, map_sub]; rfl
      rw [hdiff_mode, hv_eq_mode j heq k, hvlim0, sub_zero, mul_zero]
    · exact False.elim (lt_irrefl _ (lt_of_le_of_lt (hmu_le j) hgt))
  have hcoord_prop : ∀ i : m, ∃ N_i : ℕ, ∀ n ≥ N_i,
      0 ≤ (y1Lim i - y0Lim i) * (v (phi n + 1) i - vLim i) ∧
      (y1Lim i - y0Lim i) * (v (phi n) i - vLim i) ≤ 0 ∧
      (y1Lim i ≠ y0Lim i →
        (y1Lim i = vLim i ∧ y0Lim i = 0 →
          0 < (y1Lim i - y0Lim i) * (v (phi n + 1) i - vLim i)) ∧
        (y1Lim i = 0 ∧ y0Lim i = vLim i →
          (y1Lim i - y0Lim i) * (v (phi n) i - vLim i) < 0)) := by
    intro i
    by_cases heqi : y1Lim i = y0Lim i
    · exact ⟨0, fun _ _ => ⟨by simp [heqi], by simp [heqi], fun h => False.elim (h heqi)⟩⟩
    · have hy1c : y1Lim i = 0 ∨ y1Lim i = vLim i :=
        hardThreshold_subseq_limit_dichotomy ((tendsto_pi_nhds.mp hv1_tend) i)
          ((tendsto_pi_nhds.mp hy1_tend) i) fun n => hy_eq (phi n + 1) i
      have hy0c : y0Lim i = 0 ∨ y0Lim i = vLim i :=
        hardThreshold_subseq_limit_dichotomy ((tendsto_pi_nhds.mp hv0_tend) i)
          ((tendsto_pi_nhds.mp hy0_tend) i) fun n => hy_eq (phi n) i
      have hvne : vLim i ≠ 0 := by
        intro hv0; rcases hy1c with h1 | h1 <;> rcases hy0c with h0 | h0 <;> simp_all
      have hvt : |vLim i| = t := by
        by_contra hne_t
        rcases lt_or_gt_of_ne hne_t with hlt | hgt
        · obtain ⟨K1, hK1⟩ := Metric.tendsto_atTop.mp ((tendsto_pi_nhds.mp hv1_tend) i)
            (t - |vLim i|) (by linarith)
          obtain ⟨K0, hK0⟩ := Metric.tendsto_atTop.mp ((tendsto_pi_nhds.mp hv0_tend) i)
            (t - |vLim i|) (by linarith)
          have h10 : ∀ n ≥ K1, y (phi n + 2) i = 0 := fun n hn => by
            rw [hy_eq]; split_ifs with hle_t
            · rfl
            · exfalso; apply hle_t
              have := hK1 n hn; rw [Real.dist_eq] at this
              linarith [abs_sub_abs_le_abs_sub (v (phi n + 1) i) (vLim i)]
          have h00 : ∀ n ≥ K0, y (phi n + 1) i = 0 := fun n hn => by
            rw [hy_eq]; split_ifs with hle_t
            · rfl
            · exfalso; apply hle_t
              have := hK0 n hn; rw [Real.dist_eq] at this
              linarith [abs_sub_abs_le_abs_sub (v (phi n) i) (vLim i)]
          exact heqi ((tendsto_nhds_unique ((tendsto_pi_nhds.mp hy1_tend) i)
            (tendsto_const_nhds.congr' ((eventually_ge_atTop K1).mono fun n hn =>
              (h10 n hn).symm))).trans
            (tendsto_nhds_unique ((tendsto_pi_nhds.mp hy0_tend) i)
              (tendsto_const_nhds.congr' ((eventually_ge_atTop K0).mono fun n hn =>
                (h00 n hn).symm))).symm)
        · have hev1 : ∀ᶠ n in atTop, y (phi n + 2) i = v (phi n + 1) i :=
            (((tendsto_pi_nhds.mp hv1_tend) i).abs.eventually (Ioi_mem_nhds hgt)).mono
              fun n hn => by
                rw [hy_eq, ite_eq_right_iff.mpr fun hp => False.elim (not_lt_of_ge hp hn)]
          have hev0 : ∀ᶠ n in atTop, y (phi n + 1) i = v (phi n) i :=
            (((tendsto_pi_nhds.mp hv0_tend) i).abs.eventually (Ioi_mem_nhds hgt)).mono
              fun n hn => by
                rw [hy_eq, ite_eq_right_iff.mpr fun hp => False.elim (not_lt_of_ge hp hn)]
          have hy1v := tendsto_nhds_unique ((tendsto_pi_nhds.mp hy1_tend) i)
            (((tendsto_pi_nhds.mp hv1_tend) i).congr' (hev1.mono fun _ h => h.symm))
          have hy0v := tendsto_nhds_unique ((tendsto_pi_nhds.mp hy0_tend) i)
            (((tendsto_pi_nhds.mp hv0_tend) i).congr' (hev0.mono fun _ h => h.symm))
          exact heqi (hy1v.trans hy0v.symm)
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp ((tendsto_pi_nhds.mp hv1_tend) i) (|vLim i| / 2)
        (by positivity)
      obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp ((tendsto_pi_nhds.mp hv0_tend) i) (|vLim i| / 2)
        (by positivity)
      obtain ⟨M1, hM1⟩ := Metric.tendsto_atTop.mp ((tendsto_pi_nhds.mp hy1_tend) i) (|vLim i| / 2)
        (by positivity)
      obtain ⟨M0, hM0⟩ := Metric.tendsto_atTop.mp ((tendsto_pi_nhds.mp hy0_tend) i) (|vLim i| / 2)
        (by positivity)
      refine ⟨max (max N1 N0) (max M1 M0), fun n hn => ?_⟩
      have hn1 : |v (phi n + 1) i - vLim i| < |vLim i| / 2 := by
        simpa [Real.dist_eq] using
          hN1 n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
      have hn0 : |v (phi n) i - vLim i| < |vLim i| / 2 := by
        simpa [Real.dist_eq] using
          hN0 n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
      have hm1 : |y (phi n + 2) i - y1Lim i| < |vLim i| / 2 := by
        simpa [Real.dist_eq] using
          hM1 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
      have hm0 : |y (phi n + 1) i - y0Lim i| < |vLim i| / 2 := by
        simpa [Real.dist_eq] using
          hM0 n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
      have hle_prod : ∀ u : ℝ, |u| ≤ t → vLim i * (u - vLim i) ≤ 0 := fun u hu => by
        have h1 : vLim i * u ≤ |vLim i| * |u| := by rw [← abs_mul]; exact le_abs_self _
        have h2 : |vLim i| * |u| ≤ t ^ 2 := by rw [hvt]; nlinarith [abs_nonneg (vLim i)]
        have h3 : (vLim i) ^ 2 = t ^ 2 := by rw [← sq_abs, hvt]
        nlinarith
      have hgt_prod : ∀ u : ℝ, t < |u| → |u - vLim i| < |vLim i| / 2 →
          0 < vLim i * (u - vLim i) := fun u hut hud => by
        have hpos : 0 < vLim i * u := by
          have hsub : -(vLim i * (u - vLim i)) ≤ |vLim i| * |u - vLim i| := by
            rw [← abs_mul]; exact neg_le_abs _
          have hlt2 : |vLim i| * |u - vLim i| < (vLim i) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_pos.mpr hvne]
          nlinarith
        have heq_abs : vLim i * u = |vLim i| * |u| := by
          rw [← abs_mul, abs_of_pos hpos]
        have h3 : (vLim i) ^ 2 = t ^ 2 := by rw [← sq_abs, hvt]
        nlinarith [show t ^ 2 < |vLim i| * |u| by rw [hvt]; nlinarith]
      rcases hy1c with h10 | h1v <;> rcases hy0c with h00 | h0v
      · exact False.elim (heqi (h10.trans h00.symm))
      · have hy1_0 : |v (phi n + 1) i| ≤ t := by
          by_contra hgt; push Not at hgt
          have heq := hy_eq (phi n + 1) i
          rw [ite_eq_right_iff.mpr fun hp => False.elim (not_lt_of_ge hp hgt)] at heq
          rw [h10, sub_zero] at hm1; rw [heq] at hm1
          linarith [abs_sub_abs_le_abs_sub (v (phi n + 1) i) (vLim i)]
        have hy0_v : t < |v (phi n) i| := by
          by_contra hle; push Not at hle
          have heq := hy_eq (phi n) i
          rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hle)] at heq
          rw [heq, h0v, zero_sub, abs_neg] at hm0; linarith
        have hpos1 := hle_prod (v (phi n + 1) i) hy1_0
        have hneg0 := hgt_prod (v (phi n) i) hy0_v hn0
        rw [h10, h0v, zero_sub]
        refine ⟨by linarith, by linarith, fun _ =>
          ⟨fun ⟨h1, _⟩ => False.elim (hvne h1.symm), fun _ => by linarith⟩⟩
      · have hy1_v : t < |v (phi n + 1) i| := by
          by_contra hle; push Not at hle
          have heq := hy_eq (phi n + 1) i
          rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hle)] at heq
          rw [heq, h1v, zero_sub, abs_neg] at hm1; linarith
        have hy0_0 : |v (phi n) i| ≤ t := by
          by_contra hgt; push Not at hgt
          have heq := hy_eq (phi n) i
          rw [ite_eq_right_iff.mpr fun hp => False.elim (not_lt_of_ge hp hgt)] at heq
          rw [h00, sub_zero] at hm0; rw [heq] at hm0
          linarith [abs_sub_abs_le_abs_sub (v (phi n) i) (vLim i)]
        have hpos1 := hgt_prod (v (phi n + 1) i) hy1_v hn1
        have hneg0 := hle_prod (v (phi n) i) hy0_0
        rw [h1v, h00, sub_zero]
        refine ⟨by linarith, by linarith, fun _ =>
          ⟨fun _ => by linarith, fun ⟨_, h0⟩ => False.elim (hvne h0.symm)⟩⟩
      · exact False.elim (heqi (h1v.trans h0v.symm))
  choose Ni hNi using hcoord_prop
  let M : ℕ := Finset.univ.sup' Finset.univ_nonempty Ni
  have hM : ∀ i : m, Ni i ≤ M := fun i => Finset.le_sup' Ni (Finset.mem_univ i)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hlim_ne
  have hy1c0 : y1Lim i₀ = 0 ∨ y1Lim i₀ = vLim i₀ :=
    hardThreshold_subseq_limit_dichotomy ((tendsto_pi_nhds.mp hv1_tend) i₀)
      ((tendsto_pi_nhds.mp hy1_tend) i₀) fun n => hy_eq (phi n + 1) i₀
  have hy0c0 : y0Lim i₀ = 0 ∨ y0Lim i₀ = vLim i₀ :=
    hardThreshold_subseq_limit_dichotomy ((tendsto_pi_nhds.mp hv0_tend) i₀)
      ((tendsto_pi_nhds.mp hy0_tend) i₀) fun n => hy_eq (phi n) i₀
  rcases hy1c0 with h1 | h1 <;> rcases hy0c0 with h0 | h0
  · exact hi₀ (h1.trans h0.symm)
  · have hpos_neg := Finset.sum_pos' (f := fun i => -((y1Lim i - y0Lim i) * (v (phi M) i - vLim i)))
      (fun i _ => neg_nonneg.mpr (hNi i M (hM i)).2.1)
      ⟨i₀, Finset.mem_univ i₀, neg_pos.mpr (((hNi i₀ M (hM i₀)).2.2 hi₀).2 ⟨h1, h0⟩)⟩
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp (hphi_ge1 M))
    rw [Nat.succ_eq_add_one] at hs
    have hzero := horth s; rw [← hs] at hzero
    simp only [Finset.sum_neg_distrib] at hpos_neg
    simp only [vecInner_def, Pi.sub_apply] at hzero
    linarith
  · have hgt := Finset.sum_pos' (fun i _ => (hNi i M (hM i)).1)
      ⟨i₀, Finset.mem_univ i₀, ((hNi i₀ M (hM i₀)).2.2 hi₀).1 ⟨h1, h0⟩⟩
    have hzero := horth (phi M)
    simp only [vecInner_def, Pi.sub_apply] at hgt hzero; linarith
  · exact hi₀ (h1.trans h0.symm)

/-- Repaired Lemma 3.2: for $\lambda_1 \ge 0$, $\lambda_2 > 0$, and
$\sigma \ge r = \|D^\top D\|_2 + \lambda_2$, the ADMM iterate sequence $\{\mathbf{w}^k\}$ is
bounded in a compact box $[-B, B]$ and all step differences converge to zero. -/
theorem admmIter_bounded_and_step_tendsto_zero [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    {lam1 lam2 sigma : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2)
    (hsigma : smoothConst D lam2 ≤ sigma) (w0 : (m → ℝ) × (m → ℝ) × (m → ℝ)) :
    let w := admmIter z D lam1 lam2 sigma w0
    (∃ B : ℝ, 0 ≤ B ∧ ∀ (k : ℕ) (i : m),
      (w k).1 i ∈ Set.Icc (-B) B ∧ (w k).2.1 i ∈ Set.Icc (-B) B ∧
      (w k).2.2 i ∈ Set.Icc (-B) B) ∧
    Tendsto (fun k => vecNormSq ((w (k + 1)).2.1 - (w k).2.1)) atTop (𝓝 0) ∧
    Tendsto (fun k => vecNormSq ((w (k + 1)).2.2 - (w k).2.2)) atTop (𝓝 0) ∧
    Tendsto (fun k => vecNormSq ((w (k + 1)).1 - (w k).1)) atTop (𝓝 0) := by
  intro w; set r := smoothConst D lam2
  have hr_pos : 0 < r := smoothConst_pos D hlam2
  have hsigma_pos : 0 < sigma := by linarith
  have hpos : 0 < lam2 + sigma := by linarith
  by_cases hm : Nonempty m
  · set H : Matrix m m ℝ := Dᵀ * D + lam2 • (1 : Matrix m m ℝ)
    obtain ⟨xMin, hxMin⟩ := hessian_exists_min z D hlam2
    obtain ⟨mu, b, hmu_bd, hquad, hnormH, hmodeH⟩ := hessian_spectral_decomp D hlam2
    let y : ℕ → m → ℝ := fun k => (w k).1
    let x : ℕ → m → ℝ := fun k => (w k).2.1
    let u : ℕ → m → ℝ := fun k => (w k).2.2
    let v : ℕ → m → ℝ := fun k => x k + sigma⁻¹ • u k
    let L : ℕ → ℝ := fun k => augLagrangianVec z D lam1 lam2 sigma (y k) (x k) (u k)
    have hgrad_xMin : ∀ x0 : m → ℝ, gradHSmoothVec z D lam2 x0 = H *ᵥ (x0 - xMin) := fun x0 => by
      rw [gradHSmoothVec_def, Matrix.mulVec_sub, hxMin]
    have hu_succ_eq : ∀ k : ℕ, u (k + 1) = -(H *ᵥ (x (k + 1) - xMin)) := fun k => by
      dsimp only [u, x]; rw [admmIter_u_succ_eq_neg_grad z D lam1 hpos w0 k, hgrad_xMin]
    have hL_step : ∀ k ≥ 1, L (k + 1) - L k ≤
        -∑ j : Fin (Fintype.card m), ((sigma - mu j) * (2 * mu j + sigma) / (2 * sigma)) *
          (b.repr (WithLp.toLp 2 (x (k + 1) - x k)) j) ^ 2 := by
      intro k hk
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
      have hy : augLagrangianVec z D lam1 lam2 sigma (y (s + 2)) (x (s + 1)) (u (s + 1)) ≤
          L (s + 1) :=
        admmYStep_isMin z D hlam1 hsigma_pos lam2 (x (s + 1)) (u (s + 1)) (y (s + 1))
      have hx_sub :=
        augLagrangianVec_sub_admmXStep z D lam1 hpos (y (s + 2)) (x (s + 1)) (u (s + 1))
      set dx := x (s + 2) - x (s + 1)
      have hx : augLagrangianVec z D lam1 lam2 sigma (y (s + 2)) (x (s + 2)) (u (s + 1)) -
            augLagrangianVec z D lam1 lam2 sigma (y (s + 2)) (x (s + 1)) (u (s + 1)) =
          -((1 / 2 : ℝ) * ⟪WithLp.toLp 2 dx, H.toEuclideanLin (WithLp.toLp 2 dx)⟫_ℝ +
            (sigma / 2) * ‖WithLp.toLp 2 dx‖ ^ 2) := by
        have hx_eq : admmXStep z D lam2 sigma (y (s + 2)) (u (s + 1)) = x (s + 2) := rfl
        rw [hx_eq] at hx_sub
        have hx_neg : x (s + 1) - x (s + 2) = -dx := by simp [dx]
        rw [hx_neg, Matrix.mulVec_neg, vecNormSq_neg, vecNormSq_neg] at hx_sub
        have hDx : vecNormSq (D *ᵥ dx) + lam2 * vecNormSq dx =
            ⟪WithLp.toLp 2 dx, H.toEuclideanLin (WithLp.toLp 2 dx)⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          have hHmul : H *ᵥ dx = Dᵀ *ᵥ (D *ᵥ dx) + lam2 • dx := by
            simp [H, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.smul_mulVec]
          change vecNormSq (D *ᵥ dx) + lam2 * vecNormSq dx = (H *ᵥ dx) ⬝ᵥ star dx
          rw [star_trivial, dotProduct_comm, hHmul, dotProduct_add, dotProduct_smul, smul_eq_mul,
            Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          simp [vecNormSq_def, dotProduct, sq]
        have hnorm_dx : ‖(WithLp.toLp 2 dx : EuclideanSpace ℝ m)‖ ^ 2 = vecNormSq dx := by
          rw [EuclideanSpace.norm_sq_eq]; simp [vecNormSq_def]
        rw [hnorm_dx, ← hDx]; linarith
      have hu := augLagrangianVec_uStep_sub z D lam1 lam2 hsigma_pos.ne'
        (y (s + 2)) (x (s + 2)) (u (s + 1))
      have hu_diff : u (s + 2) - u (s + 1) = -(H *ᵥ dx) := by
        rw [hu_succ_eq (s + 1), hu_succ_eq s]; ext i
        simp only [dx, Matrix.mulVec_sub, Pi.neg_apply, Pi.sub_apply]; ring
      have hu_norm : vecNormSq (u (s + 2) - u (s + 1)) =
          ‖H.toEuclideanLin (WithLp.toLp 2 dx)‖ ^ 2 := by
        rw [hu_diff, vecNormSq_neg, EuclideanSpace.norm_sq_eq]; simp [vecNormSq_def]
      have hparseval : ‖(WithLp.toLp 2 dx : EuclideanSpace ℝ m)‖ ^ 2 =
          ∑ j : Fin (Fintype.card m), (b.repr (WithLp.toLp 2 dx) j) ^ 2 := by
        simpa only [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
          (b.sum_sq_norm_inner_right (WithLp.toLp 2 dx)).symm
      change L (s + 2) - L (s + 1) ≤ _
      have hu' : L (s + 2) -
          augLagrangianVec z D lam1 lam2 sigma (y (s + 2)) (x (s + 2)) (u (s + 1)) =
          (1 / sigma) * ‖H.toEuclideanLin (WithLp.toLp 2 dx)‖ ^ 2 := by
        rw [← hu_norm]; exact hu
      have hcomb : L (s + 2) - L (s + 1) ≤
          -((1 / 2 : ℝ) * ⟪WithLp.toLp 2 dx, H.toEuclideanLin (WithLp.toLp 2 dx)⟫_ℝ +
            (sigma / 2) * ‖WithLp.toLp 2 dx‖ ^ 2) +
            (1 / sigma) * ‖H.toEuclideanLin (WithLp.toLp 2 dx)‖ ^ 2 := by linarith
      dsimp only [H] at hcomb
      rw [hquad, hnormH, hparseval, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, neg_add,
        ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib] at hcomb
      refine le_trans hcomb (le_of_eq ?_)
      simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; field_simp; ring
    have hL_anti : Antitone (fun k => L (k + 1)) := antitone_nat_of_succ_le fun k => by
      have hnonneg : 0 ≤ ∑ j : Fin (Fintype.card m),
          ((sigma - mu j) * (2 * mu j + sigma) / (2 * sigma)) *
            (b.repr (WithLp.toLp 2 (x (k + 2) - x (k + 1))) j) ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg (div_nonneg (mul_nonneg (by linarith [(hmu_bd j).2])
          (by linarith [(hmu_bd j).1])) (by positivity)) (sq_nonneg _)
      linarith [hL_step (k + 1) (by omega)]
    have hL_lower : ∀ k : ℕ,
        (1 / 2 : ℝ) * ∑ j : Fin (Fintype.card m),
          (mu j * (sigma - mu j) / sigma) * (b.repr (WithLp.toLp 2 (x (k + 1) - xMin)) j) ^ 2 ≤
          L (k + 1) := by
      intro k
      set e := WithLp.toLp 2 (x (k + 1) - xMin)
      have hexp := hSmooth_expand (colMat z) D lam2 (colMat (x (k + 1))) (colMat xMin)
      have hgrad0 : gradHSmooth (colMat z) D lam2 (colMat xMin) = 0 := by
        rw [← colMat_gradHSmoothVec, hgrad_xMin, sub_self, Matrix.mulVec_zero]
        ext i j; cases j; rfl
      have hsmooth_ge :
          (1 / 2 : ℝ) * ⟪e, H.toEuclideanLin e⟫_ℝ ≤ hSmoothVec z D lam2 (x (k + 1)) := by
        rw [← hSmoothVec_eq_hSmooth, ← hSmoothVec_eq_hSmooth, hgrad0, ← colMat_sub] at hexp
        have h1 : frobInner 0 (colMat (x (k + 1) - xMin)) = 0 := by simp [frobInner_def]
        have h2 : frobInner (H * colMat (x (k + 1) - xMin)) (colMat (x (k + 1) - xMin)) =
            ⟪e, H.toEuclideanLin e⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, ← colMat_mulVec]
          simp only [frobInner_def, Finset.univ_unique, Finset.sum_singleton, colMat_apply,
            dotProduct, star_trivial, e]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Matrix.toEuclideanLin, Matrix.mulVec_sub]
        rw [h1, h2] at hexp
        linarith [hSmoothVec_nonneg z D hlam2.le xMin]
      have hcomp : vecInner (u (k + 1)) (x (k + 1) - y (k + 1)) +
          (sigma / 2) * vecNormSq (x (k + 1) - y (k + 1)) =
          (sigma / 2) * vecNormSq (x (k + 1) - y (k + 1) + sigma⁻¹ • u (k + 1)) -
            (1 / (2 * sigma)) * vecNormSq (u (k + 1)) := by
        simp only [vecInner_def, vecNormSq_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ => ?_; field_simp; ring
      have hu_norm : vecNormSq (u (k + 1)) = ‖H.toEuclideanLin e‖ ^ 2 := by
        rw [hu_succ_eq k, vecNormSq_neg, EuclideanSpace.norm_sq_eq]
        simp [vecNormSq_def, e, Matrix.mulVec_sub]
      have hlam_nn : 0 ≤ lam1 * (vecL0Norm (y (k + 1)) : ℝ) :=
        mul_nonneg hlam1 (Nat.cast_nonneg _)
      have hsq_nn : 0 ≤ (sigma / 2) * vecNormSq (x (k + 1) - y (k + 1) + sigma⁻¹ • u (k + 1)) :=
        mul_nonneg (by positivity) (vecNormSq_nonneg _)
      have hmain : (1 / 2 : ℝ) * ⟪e, H.toEuclideanLin e⟫_ℝ -
          (1 / (2 * sigma)) * ‖H.toEuclideanLin e‖ ^ 2 ≤ L (k + 1) := by
        dsimp only [L]
        rw [augLagrangianVec_def, add_assoc _ (vecInner _ _), hcomp, hu_norm]
        linarith
      dsimp only [H] at hmain
      refine le_trans (le_of_eq ?_) hmain
      rw [hquad, hnormH, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; field_simp
    have hL_nonneg : ∀ k : ℕ, 0 ≤ L (k + 1) := fun k =>
      le_trans (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (div_nonneg (mul_nonneg (by linarith [(hmu_bd j).1])
          (by linarith [(hmu_bd j).2])) hsigma_pos.le) (sq_nonneg _))) (hL_lower k)
    have hv_mode_eq : ∀ (k : ℕ) (j : Fin (Fintype.card m)),
        b.repr (WithLp.toLp 2 (v (k + 1) - xMin)) j =
          (1 - mu j / sigma) * b.repr (WithLp.toLp 2 (x (k + 1) - xMin)) j := fun k j => by
      have hv_lin : WithLp.toLp 2 (v (k + 1) - xMin) =
          WithLp.toLp 2 (x (k + 1) - xMin) -
            sigma⁻¹ • H.toEuclideanLin (WithLp.toLp 2 (x (k + 1) - xMin)) := by
        ext i; simp [v, hu_succ_eq, Matrix.toEuclideanLin, Matrix.mulVec_sub]; ring
      rw [hv_lin, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hmodeH]
      ring
    have hdx_lt : ∀ j : Fin (Fintype.card m), mu j < sigma →
        Tendsto (fun k => b.repr (WithLp.toLp 2 (x (k + 1) - x k)) j) atTop (𝓝 0) := by
      intro j hlt
      have hL_conv := tendsto_atTop_ciInf hL_anti ⟨0, Set.forall_mem_range.mpr hL_nonneg⟩
      have hL_diff : Tendsto (fun k => L (k + 1) - L (k + 2)) atTop (𝓝 0) := by
        simpa using hL_conv.sub (hL_conv.comp (tendsto_add_atTop_nat 1))
      set c := (sigma - mu j) * (2 * mu j + sigma) / (2 * sigma)
      have hc : 0 < c :=
        div_pos (mul_pos (by linarith) (by linarith [(hmu_bd j).1])) (by positivity)
      have hsq : Tendsto (fun k => (b.repr (WithLp.toLp 2 (x (k + 2) - x (k + 1))) j) ^ 2)
          atTop (𝓝 0) := by
        have hbd : Tendsto (fun k => c * (b.repr (WithLp.toLp 2 (x (k + 2) - x (k + 1))) j) ^ 2)
            atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL_diff
            (fun _ => mul_nonneg hc.le (sq_nonneg _)) fun k => by
              have hs := Finset.single_le_sum (f := fun l =>
                  ((sigma - mu l) * (2 * mu l + sigma) / (2 * sigma)) *
                    (b.repr (WithLp.toLp 2 (x (k + 2) - x (k + 1))) l) ^ 2)
                (fun l _ => mul_nonneg (div_nonneg (mul_nonneg (by linarith [(hmu_bd l).2])
                  (by linarith [(hmu_bd l).1])) (by positivity)) (sq_nonneg _)) (Finset.mem_univ j)
              linarith [hL_step (k + 1) (by omega)]
        have hmul := hbd.const_mul c⁻¹
        simpa only [mul_zero, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using hmul
      have habs : Tendsto (fun k => |b.repr (WithLp.toLp 2 (x (k + 2) - x (k + 1))) j|)
          atTop (𝓝 0) := by simpa [Real.sqrt_sq_eq_abs] using hsq.sqrt
      exact (tendsto_add_atTop_iff_nat 1).mp (tendsto_zero_iff_norm_tendsto_zero.mpr habs)
    have hv_mode_bd : ∀ j : Fin (Fintype.card m),
        ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ k : ℕ, |b.repr (WithLp.toLp 2 (v (k + 1) - xMin)) j| ≤ Mj := by
      intro j
      rcases lt_or_eq_of_le (le_trans (hmu_bd j).2 hsigma) with hlt | heq
      · set c := mu j * (sigma - mu j) / (2 * sigma)
        have hc : 0 < c :=
          div_pos (mul_pos (by linarith [(hmu_bd j).1]) (by linarith)) (by positivity)
        have hsq_bd : ∀ k, (b.repr (WithLp.toLp 2 (x (k + 1) - xMin)) j) ^ 2 ≤ max (L 1) 0 / c :=
          fun k => by
            have h1 := hL_lower k
            have hs := Finset.single_le_sum (f := fun l =>
                (mu l * (sigma - mu l) / sigma) *
                  (b.repr (WithLp.toLp 2 (x (k + 1) - xMin)) l) ^ 2)
              (fun l _ => mul_nonneg (div_nonneg (mul_nonneg (by linarith [(hmu_bd l).1])
                (by linarith [(hmu_bd l).2])) hsigma_pos.le) (sq_nonneg _)) (Finset.mem_univ j)
            have h2 : c * (b.repr (WithLp.toLp 2 (x (k + 1) - xMin)) j) ^ 2 ≤ L (k + 1) := by
              have hhalf : c * (b.repr (WithLp.toLp 2 (x (k + 1) - xMin)) j) ^ 2 =
                  (1 / 2 : ℝ) * ((mu j * (sigma - mu j) / sigma) *
                    (b.repr (WithLp.toLp 2 (x (k + 1) - xMin)) j) ^ 2) := by
                simp only [c]; ring
              linarith
            have hL1 := hL_anti (Nat.zero_le k)
            exact (le_div_iff₀ hc).mpr (by linarith [le_max_left (L 1) 0])
        refine ⟨Real.sqrt (max (L 1) 0 / c), Real.sqrt_nonneg _, fun k => ?_⟩
        rw [hv_mode_eq, abs_mul]
        have h1m : |1 - mu j / sigma| ≤ 1 := by
          rw [abs_le]; constructor
          · linarith [show mu j / sigma ≤ 1 from (div_le_one hsigma_pos).mpr hlt.le]
          · linarith [show (0 : ℝ) ≤ mu j / sigma from
              div_nonneg (by linarith [(hmu_bd j).1]) hsigma_pos.le]
        have habs_e : |b.repr (WithLp.toLp 2 (x (k + 1) - xMin)) j| ≤
            Real.sqrt (max (L 1) 0 / c) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hsq_bd k)
        calc |1 - mu j / sigma| * |b.repr (WithLp.toLp 2 (x (k + 1) - xMin)) j|
            ≤ 1 * Real.sqrt (max (L 1) 0 / c) :=
              mul_le_mul h1m habs_e (abs_nonneg _) zero_le_one
          _ = Real.sqrt (max (L 1) 0 / c) := one_mul _
      · refine ⟨0, le_rfl, fun k => ?_⟩
        rw [hv_mode_eq, heq, div_self hsigma_pos.ne', sub_self, zero_mul, abs_zero]
    choose Mj hMj_nn hMj using hv_mode_bd
    let Mv_sq : ℝ := ∑ j : Fin (Fintype.card m), (Mj j) ^ 2
    let Bv : ℝ := Real.sqrt Mv_sq + ‖WithLp.toLp 2 xMin‖
    have hv_bd : ∀ (k : ℕ) (i : m), |v (k + 1) i| ≤ Bv := fun k i => by
      have hi_le : |v (k + 1) i| ≤ ‖WithLp.toLp 2 (v (k + 1))‖ := by
        rw [← Real.sqrt_sq_eq_abs]
        have hsq : (v (k + 1) i) ^ 2 ≤ ‖WithLp.toLp 2 (v (k + 1))‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simpa only [Real.norm_eq_abs, sq_abs] using
            Finset.single_le_sum (fun l _ => sq_nonneg (v (k + 1) l)) (Finset.mem_univ i)
        simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
      have htri : ‖WithLp.toLp 2 (v (k + 1))‖ ≤
          ‖WithLp.toLp 2 (v (k + 1) - xMin)‖ + ‖WithLp.toLp 2 xMin‖ := by
        have := norm_add_le (WithLp.toLp 2 (v (k + 1) - xMin)) (WithLp.toLp 2 xMin)
        rwa [show WithLp.toLp 2 (v (k + 1) - xMin) + WithLp.toLp 2 xMin = WithLp.toLp 2 (v (k + 1))
          by ext l; simp] at this
      have hnorm_sq : ‖WithLp.toLp 2 (v (k + 1) - xMin)‖ ^ 2 ≤ Mv_sq := by
        have hp : ‖WithLp.toLp 2 (v (k + 1) - xMin)‖ ^ 2 =
            ∑ j : Fin (Fintype.card m), (b.repr (WithLp.toLp 2 (v (k + 1) - xMin)) j) ^ 2 := by
          simpa only [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
            (b.sum_sq_norm_inner_right (WithLp.toLp 2 (v (k + 1) - xMin))).symm
        rw [hp]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← sq_abs (b.repr _ j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hMj j k) 2
      have hnorm_le : ‖WithLp.toLp 2 (v (k + 1) - xMin)‖ ≤ Real.sqrt Mv_sq := by
        rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hnorm_sq
      linarith
    have hv_diff : Tendsto (fun k => vecNormSq (v (k + 1) - v k)) atTop (𝓝 0) := by
      refine (tendsto_add_atTop_iff_nat 1).mp ?_
      have heq_sum : ∀ k, vecNormSq (v (k + 2) - v (k + 1)) =
          ∑ j : Fin (Fintype.card m), (b.repr (WithLp.toLp 2 (v (k + 2) - v (k + 1))) j) ^ 2 :=
        fun k => by
          have hn : vecNormSq (v (k + 2) - v (k + 1)) =
              ‖WithLp.toLp 2 (v (k + 2) - v (k + 1))‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [vecNormSq_def]
          rw [hn]
          simpa only [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
            (b.sum_sq_norm_inner_right (WithLp.toLp 2 (v (k + 2) - v (k + 1)))).symm
      simp_rw [heq_sum]
      rw [show (0 : ℝ) = ∑ _ : Fin (Fintype.card m), (0 : ℝ) ^ 2 by simp]
      refine tendsto_finset_sum_nhds Finset.univ fun j _ => Tendsto.pow ?_ 2
      have hdiff_mode : ∀ k, b.repr (WithLp.toLp 2 (v (k + 2) - v (k + 1))) j =
          (1 - mu j / sigma) * b.repr (WithLp.toLp 2 (x (k + 2) - x (k + 1))) j := fun k => by
        have h1 : WithLp.toLp 2 (v (k + 2) - v (k + 1)) =
            WithLp.toLp 2 (v (k + 2) - xMin) - WithLp.toLp 2 (v (k + 1) - xMin) := by
          ext i; simp
        have h2 : WithLp.toLp 2 (x (k + 2) - x (k + 1)) =
            WithLp.toLp 2 (x (k + 2) - xMin) - WithLp.toLp 2 (x (k + 1) - xMin) := by
          ext i; simp
        rw [h1, map_sub, PiLp.sub_apply, hv_mode_eq (k + 1) j, hv_mode_eq k j, h2, map_sub,
          PiLp.sub_apply]; ring
      simp_rw [hdiff_mode]
      rcases lt_or_eq_of_le (le_trans (hmu_bd j).2 hsigma) with hlt | heq
      · simpa using ((hdx_lt j hlt).comp (tendsto_add_atTop_nat 1)).const_mul (1 - mu j / sigma)
      · simp [heq, hsigma_pos.ne']
    have hy_diff_succ : Tendsto (fun k => vecNormSq (y (k + 2) - y (k + 1))) atTop (𝓝 0) := by
      by_cases hlam1_0 : lam1 = 0
      · have hy_eq_v : ∀ k, y (k + 1) = v k := fun k => by
          ext i; change admmYStep lam1 sigma (x k) (u k) i = v k i
          rw [admmYStep_apply, hardThresholdVec_apply, hlam1_0, mul_zero, zero_div, Real.sqrt_zero]
          split_ifs with hle
          · exact (abs_nonpos_iff.mp hle).symm
          · rfl
        exact hv_diff.congr fun k => by rw [← hy_eq_v (k + 1), ← hy_eq_v k]
      · have hlam1_pos : 0 < lam1 := lt_of_le_of_ne hlam1 (Ne.symm hlam1_0)
        set t := Real.sqrt (2 * lam1 / sigma)
        have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
        refine y_diff_tendsto_zero_of_spectral y v ht_pos (fun k i => rfl) hv_bd hv_diff
          (Fintype.card m) mu b sigma (fun j => le_trans (hmu_bd j).2 hsigma) (xMin := xMin)
          (fun j heq k => by rw [hv_mode_eq k j, heq, div_self hsigma_pos.ne', sub_self, zero_mul])
          fun j hlt => ?_
        refine (tendsto_add_atTop_iff_nat 1).mp ?_
        have hid_mode : ∀ k, b.repr (WithLp.toLp 2 (y (k + 3) - y (k + 2))) j =
            (1 + mu j / sigma) * b.repr (WithLp.toLp 2 (x (k + 3) - x (k + 2))) j -
              (mu j / sigma) * b.repr (WithLp.toLp 2 (x (k + 2) - x (k + 1))) j := fun k => by
          have hy_x_u : ∀ s, y (s + 1) = x (s + 1) - sigma⁻¹ • (u (s + 1) - u s) := fun s => by
            ext i; have hu_step : u (s + 1) i = u s i + sigma * (x (s + 1) i - y (s + 1) i) := rfl
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [hu_step]; field_simp; ring
          have hy_diff_eq : WithLp.toLp 2 (y (k + 3) - y (k + 2)) =
              WithLp.toLp 2 (x (k + 3) - x (k + 2)) +
                sigma⁻¹ • H.toEuclideanLin (WithLp.toLp 2 (x (k + 3) - x (k + 2))) -
                sigma⁻¹ • H.toEuclideanLin (WithLp.toLp 2 (x (k + 2) - x (k + 1))) := by
            rw [hy_x_u (k + 2), hy_x_u (k + 1)]
            have hu1 : u (k + 3) - u (k + 2) = -(H *ᵥ (x (k + 3) - x (k + 2))) := by
              rw [hu_succ_eq (k + 2), hu_succ_eq (k + 1)]; ext i
              simp only [Matrix.mulVec_sub, Pi.neg_apply, Pi.sub_apply]; ring
            have hu0 : u (k + 2) - u (k + 1) = -(H *ᵥ (x (k + 2) - x (k + 1))) := by
              rw [hu_succ_eq (k + 1), hu_succ_eq k]; ext i
              simp only [Matrix.mulVec_sub, Pi.neg_apply, Pi.sub_apply]; ring
            ext i
            have hi1 := congr_fun hu1 i; have hi0 := congr_fun hu0 i
            simp only [Pi.sub_apply, Pi.neg_apply] at hi1 hi0
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.sub_apply,
              PiLp.smul_apply, Matrix.toEuclideanLin]
            change x (k + 3) i - sigma⁻¹ * (u (k + 3) i - u (k + 2) i) -
                (x (k + 2) i - sigma⁻¹ * (u (k + 2) i - u (k + 1) i)) =
              x (k + 3) i - x (k + 2) i + sigma⁻¹ * (H *ᵥ (x (k + 3) - x (k + 2))) i -
                sigma⁻¹ * (H *ᵥ (x (k + 2) - x (k + 1))) i
            rw [hi1, hi0]; ring
          rw [hy_diff_eq, map_sub, map_add, map_smul, map_smul, PiLp.sub_apply, PiLp.add_apply,
            PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hmodeH, hmodeH]
          ring
        simp_rw [hid_mode]
        simpa using (((hdx_lt j hlt).comp (tendsto_add_atTop_nat 2)).const_mul
          (1 + mu j / sigma)).sub
          (((hdx_lt j hlt).comp (tendsto_add_atTop_nat 1)).const_mul (mu j / sigma))
    have hy_tendsto : Tendsto (fun k => vecNormSq (y (k + 1) - y k)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mp hy_diff_succ
    have hx_rec : ∀ (k : ℕ) (i : m),
        x (k + 1) i = (1 / 2 : ℝ) * (x k i + y (k + 1) i + v (k + 1) i - v k i) := fun k i => by
      have hu_step : u (k + 1) i = u k i + sigma * (x (k + 1) i - y (k + 1) i) := rfl
      simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hu_step]; field_simp; ring
    have hx_tendsto : Tendsto (fun k => vecNormSq (x (k + 1) - x k)) atTop (𝓝 0) := by
      simp only [vecNormSq_def, Pi.sub_apply]
      rw [show (0 : ℝ) = ∑ _ : m, (0 : ℝ) ^ 2 by simp]
      refine tendsto_finset_sum_nhds Finset.univ fun i _ => Tendsto.pow ?_ 2
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (contraction_tendsto_zero
          (d := fun k => (1 / 2 : ℝ) * (|(y (k + 2) - y (k + 1)) i| +
            |(v (k + 2) - v (k + 1)) i| + |(v (k + 1) - v k) i|))
          (fun _ => abs_nonneg _) (fun k => ?_) ?_)
      · have hdiff : x (k + 2) i - x (k + 1) i =
            (1 / 2 : ℝ) * (x (k + 1) i - x k i) +
            (1 / 2 : ℝ) * ((y (k + 2) i - y (k + 1) i) + (v (k + 2) i - v (k + 1) i) -
              (v (k + 1) i - v k i)) := by
          rw [hx_rec (k + 1) i, hx_rec k i]; ring
        rw [hdiff]
        have h1 := abs_add_le ((1 / 2 : ℝ) * (x (k + 1) i - x k i))
          ((1 / 2 : ℝ) * ((y (k + 2) i - y (k + 1) i) + (v (k + 2) i - v (k + 1) i) -
            (v (k + 1) i - v k i)))
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
        have h2 : |(y (k + 2) i - y (k + 1) i) + (v (k + 2) i - v (k + 1) i) -
            (v (k + 1) i - v k i)| ≤
            |(y (k + 2) - y (k + 1)) i| + |(v (k + 2) - v (k + 1)) i| + |(v (k + 1) - v k) i| := by
          have := abs_sub_le ((y (k + 2) i - y (k + 1) i) + (v (k + 2) i - v (k + 1) i)) 0
            (v (k + 1) i - v k i)
          rw [sub_zero, zero_sub, abs_neg] at this
          exact le_trans this (add_le_add (abs_add_le _ _) le_rfl)
        simp only [Real.norm_eq_abs]
        linarith
      · have hyc := vecNormSq_tendsto_coord hy_diff_succ i
        have hvc1 := vecNormSq_tendsto_coord ((tendsto_add_atTop_iff_nat 1).mpr hv_diff) i
        have hvc0 := vecNormSq_tendsto_coord hv_diff i
        simpa using ((hyc.add hvc1).add hvc0).const_mul (1 / 2 : ℝ)
    have hu_tendsto : Tendsto (fun k => vecNormSq (u (k + 1) - u k)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [r, mul_zero] using hx_tendsto.const_mul (r ^ 2))
        (Filter.Eventually.of_forall fun _ => vecNormSq_nonneg _)
        ((eventually_ge_atTop 1).mono fun k hk =>
          admmIter_u_diff_normSq_le z D lam1 hlam2.le hpos w0 hk)
    refine ⟨?_, hx_tendsto, hu_tendsto, hy_tendsto⟩
    have huniv : (Finset.univ : Finset m).Nonempty := Finset.univ_nonempty
    let Bv0 : ℝ := max Bv (max (Finset.univ.sup' huniv fun i => |v 0 i|)
      (Finset.univ.sup' huniv fun i => |y 0 i|))
    have hv_all : ∀ k i, |v k i| ≤ Bv0 := by
      intro k i; cases k with
      | zero =>
        exact le_trans (Finset.le_sup' (fun j => |v 0 j|) (Finset.mem_univ i))
          (le_trans (le_max_left _ _) (le_max_right _ _))
      | succ k => exact le_trans (hv_bd k i) (le_max_left _ _)
    have hy_all : ∀ k i, |y k i| ≤ Bv0 := by
      intro k i; cases k with
      | zero =>
        exact le_trans (Finset.le_sup' (fun j => |y 0 j|) (Finset.mem_univ i))
          (le_trans (le_max_right _ _) (le_max_right _ _))
      | succ k =>
        change |admmYStep lam1 sigma (x k) (u k) i| ≤ Bv0
        simp only [admmYStep_apply, hardThresholdVec_apply]; split_ifs
        · rw [abs_zero]; exact le_trans (abs_nonneg _) (hv_all 0 i)
        · exact hv_all k i
    let Bx : ℝ := max (Finset.univ.sup' huniv fun i => |x 0 i|) (3 * Bv0)
    have hBx_nn : 0 ≤ Bx :=
      le_trans (abs_nonneg _)
        (le_trans (Finset.le_sup' (fun i => |x 0 i|) (Finset.mem_univ hm.some)) (le_max_left _ _))
    have hx_all : ∀ k i, |x k i| ≤ Bx := by
      intro k i; induction k with
      | zero =>
        exact le_trans (Finset.le_sup' (fun j => |x 0 j|) (Finset.mem_univ i)) (le_max_left _ _)
      | succ k ih =>
        rw [hx_rec k i, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have h1 : |x k i + y (k + 1) i + v (k + 1) i - v k i| ≤
            |x k i| + |y (k + 1) i| + |v (k + 1) i| + |v k i| := by
          have := abs_sub_le (x k i + y (k + 1) i + v (k + 1) i) 0 (v k i)
          rw [sub_zero, zero_sub, abs_neg] at this
          linarith [abs_add_le (x k i + y (k + 1) i) (v (k + 1) i),
            abs_add_le (x k i) (y (k + 1) i)]
        linarith [ih, hy_all (k + 1) i, hv_all (k + 1) i, hv_all k i, le_max_right
          (Finset.univ.sup' huniv fun i => |x 0 i|) (3 * Bv0)]
    let Bu : ℝ := max (Finset.univ.sup' huniv fun i => |u 0 i|)
      (Finset.univ.sup' huniv fun i => ∑ l : m, |H i l| * Bx + |(Dᵀ *ᵥ z) i|)
    have hu_all : ∀ k i, |u k i| ≤ Bu := by
      intro k i; cases k with
      | zero =>
        exact le_trans (Finset.le_sup' (fun j => |u 0 j|) (Finset.mem_univ i)) (le_max_left _ _)
      | succ j =>
        refine le_trans ?_ (le_max_right _ _)
        dsimp only [u]; rw [admmIter_u_succ_eq_neg_grad z D lam1 hpos w0 j]
        simp only [gradHSmoothVec_def, Pi.neg_apply, Pi.sub_apply, abs_neg,
          Matrix.mulVec, dotProduct]
        refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ i))
        have htri := abs_sub_le (∑ l : m, H i l * x (j + 1) l) 0 ((Dᵀ *ᵥ z) i)
        rw [sub_zero, zero_sub, abs_neg] at htri
        have hsum_le : ∑ l : m, |H i l * x (j + 1) l| ≤ ∑ l : m, |H i l| * Bx :=
          Finset.sum_le_sum fun l _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx_all (j + 1) l) (abs_nonneg _)
        exact le_trans htri (add_le_add (le_trans (Finset.abs_sum_le_sum_abs _ _) hsum_le) le_rfl)
    refine ⟨max Bx (max Bv0 Bu), le_trans hBx_nn (le_max_left _ _), fun k i => ?_⟩
    exact ⟨abs_le.mp (le_trans (hy_all k i) (le_trans (le_max_left _ _) (le_max_right _ _))),
      abs_le.mp (le_trans (hx_all k i) (le_max_left _ _)),
      abs_le.mp (le_trans (hu_all k i) (le_trans (le_max_right _ _) (le_max_right _ _)))⟩
  · have hemp : IsEmpty m := not_nonempty_iff.mp hm
    have hns0 : ∀ f : ℕ → m → ℝ, Tendsto (fun k => vecNormSq (f k)) atTop (𝓝 0) := fun f => by
      simp only [vecNormSq_def, Finset.univ_eq_empty, Finset.sum_empty]; exact tendsto_const_nhds
    exact ⟨⟨0, le_rfl, fun _ i => IsEmpty.elim hemp i⟩, hns0 _, hns0 _, hns0 _⟩

/-- Erratum 6 counterexample for Lemma 3.2: in the Appendix proof Eq. (32) of Lemma 3.2,
the coercivity weight $\frac{1}{4r} - \frac{1}{2\sigma}$ is negative whenever $\sigma < 2 r$; and
when $\lambda_2 = 0$ and $\sigma = 1 < r = 4$ (so $\sigma < 2r$), the ADMM iterates fail to have
vanishing step differences ($\lim_{k\to\infty}\|\mathbf{y}^{k+1}-\mathbf{y}^k\|_2^2 \neq 0$).
(For $\lambda_2 > 0$, Lemma 3.2's stated threshold $\sigma \ge r$ holds via
`admmIter_bounded_and_step_tendsto_zero`.) -/
theorem erratum6_step_not_tendsto_zero_when_sigma_lt_2r :
    let z : Fin 1 → ℝ := fun _ => -1; let D : Matrix (Fin 1) (Fin 1) ℝ := !![(2 : ℝ)]
    let r : ℝ := smoothConst D 0
    let w0 : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) := (0, fun _ => -1 / 3, fun _ => -2 / 3)
    r = 4 ∧ (1 : ℝ) < 2 * r ∧ (1 / (4 * r) - 1 / (2 * (1 : ℝ))) < 0 ∧
      ¬ Tendsto (fun k => vecNormSq ((admmIter z D (1 / 2) 0 1 w0 (k + 1)).1 -
        (admmIter z D (1 / 2) 0 1 w0 k).1)) atTop (𝓝 0) := by
  intro z D r w0
  have hr : r = 4 := by dsimp [r, D]; rw [smoothConst_fin1]; norm_num
  refine ⟨hr, by linarith, by rw [hr]; norm_num, ?_⟩
  set w := admmIter z D (1 / 2) 0 1 w0
  have hthr : Real.sqrt (2 * (1 / 2 : ℝ) / 1) = 1 := by norm_num
  let Inv : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) → Prop := fun st =>
    st.2.2 0 = -4 * st.2.1 0 - 2 ∧ -1 / 2 ≤ st.2.1 0 ∧ st.2.1 0 ≤ -4 / 15
  have hstep_inv : ∀ st, Inv st → Inv (admmStep z D (1 / 2) 0 1 st) ∧
      ((st.2.1 0 ≤ -1 / 3 → (admmStep z D (1 / 2) 0 1 st).1 0 = 0 ∧
          (admmStep z D (1 / 2) 0 1 st).2.1 0 = (4 / 5) * st.2.1 0) ∧
       (-1 / 3 < st.2.1 0 → (admmStep z D (1 / 2) 0 1 st).1 0 < -1 ∧
          (admmStep z D (1 / 2) 0 1 st).2.1 0 < -1 / 3)) := by
    rintro ⟨y, x, u⟩ ⟨hu_eq, hlo, hhi⟩
    have hc : (x + (1 : ℝ)⁻¹ • u) 0 = -3 * x 0 - 2 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, inv_one, one_mul]; linarith
    by_cases hle : x 0 ≤ -1 / 3
    · have habs : |(x + (1 : ℝ)⁻¹ • u) 0| ≤ 1 := by rw [hc, abs_le]; constructor <;> linarith
      have hst : admmStep z D (1 / 2) 0 1 (y, x, u) =
          ((fun _ => 0), (fun _ => (4 / 5) * x 0), (fun _ => -4 * ((4 / 5) * x 0) - 2)) :=
        fin1_admmStep_eq z D (1 / 2) (by norm_num) (y, x, u) 0 ((4 / 5) * x 0) _
          (by simp only [admmYStep_apply, hardThresholdVec_apply, hthr]
              exact ite_eq_left_iff.mpr fun hn => False.elim (hn habs))
          (by simp [D, z]; linarith) (by linarith)
      rw [hst]; refine ⟨⟨rfl, by linarith, by linarith⟩,
        ⟨fun _ => ⟨rfl, rfl⟩, fun hgt => False.elim (not_lt_of_ge hle hgt)⟩⟩
    · push Not at hle
      have habs : ¬ (|(x + (1 : ℝ)⁻¹ • u) 0| ≤ 1) := by
        rw [hc, abs_le]; push Not; intro _; linarith
      have hst : admmStep z D (1 / 2) 0 1 (y, x, u) =
          ((fun _ => -3 * x 0 - 2), (fun _ => (1 / 5) * (x 0 - 2)),
            (fun _ => -4 * ((1 / 5) * (x 0 - 2)) - 2)) :=
        fin1_admmStep_eq z D (1 / 2) (by norm_num) (y, x, u) (-3 * x 0 - 2) ((1 / 5) * (x 0 - 2)) _
          (by simp only [admmYStep_apply, hardThresholdVec_apply, hthr]
              rw [ite_eq_right_iff.mpr fun hp => False.elim (habs hp), hc])
          (by simp [D, z]; linarith) (by linarith)
      rw [hst]; refine ⟨⟨rfl, by linarith, by linarith⟩,
        ⟨fun hle' => False.elim (not_le_of_gt hle hle'),
         fun _ => ⟨by dsimp; linarith, by dsimp; linarith⟩⟩⟩
  have hw_inv : ∀ k : ℕ, Inv (w k) := fun k => by
    induction k with
    | zero => simp only [w, admmIter_zero, Inv, w0]; norm_num
    | succ k ih => exact (hstep_inv (w k) ih).1
  intro htend; obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
  have hnot_all_le : ∃ k ≥ K, -1 / 3 < (w k).2.1 0 := by
    by_contra hall; push Not at hall
    have hgeom : ∀ n : ℕ, (w (K + n)).2.1 0 = (4 / 5 : ℝ) ^ n * (w K).2.1 0 := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep := ((hstep_inv _ (hw_inv _)).2.1 (hall _ (Nat.le_add_right K n))).2
        change (admmStep z D (1 / 2) 0 1 (w (K + n))).2.1 0 = _; rw [hstep, ih]; ring
    have hpow : Tendsto (fun n : ℕ => (4 / 5 : ℝ) ^ n * (w K).2.1 0) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 / 5 : ℝ)) (by norm_num)
        (by norm_num)).mul_const _
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) (1 / 3) (by norm_num)
    have hN1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, ← hgeom N,
      abs_of_nonpos (by linarith [hall (K + N) (Nat.le_add_right K N)])] at hN1
    linarith [hall (K + N) (Nat.le_add_right K N)]
  obtain ⟨k, hkK, hgt⟩ := hnot_all_le
  obtain ⟨_, hx1⟩ := (hstep_inv (w k) (hw_inv k)).2.2 hgt
  have hy2 := ((hstep_inv (w (k + 1)) (hw_inv (k + 1))).2.1 hx1.le).1
  have hdist := hK (k + 1) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (vecNormSq_nonneg _), vecNormSq_def,
    Fin.sum_univ_one] at hdist
  change ((admmStep z D (1 / 2) 0 1 (w (k + 1))).1 0 -
    (admmStep z D (1 / 2) 0 1 (w k)).1 0) ^ 2 < 1 at hdist
  rw [hy2] at hdist; nlinarith

end BoundednessAndStepConvergence

section ConvergenceTheorem

variable {p m : Type*} [Fintype p] [Fintype m]

private lemma tendsto_prev_of_step_tendsto_zero {f : ℕ → m → ℝ} {psi : ℕ → ℕ} {lim : m → ℝ}
    (hpsi : Tendsto psi atTop atTop)
    (hsucc : Tendsto (fun j => f (psi j + 1)) atTop (𝓝 lim))
    (hdiff : Tendsto (fun k => vecNormSq (f (k + 1) - f k)) atTop (𝓝 0)) :
    Tendsto (fun j => f (psi j)) atTop (𝓝 lim) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have hsq : Tendsto (fun k => (f (k + 1) i - f k i) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff (fun _ => sq_nonneg _)
      (fun k => Finset.single_le_sum (fun j _ => sq_nonneg ((f (k + 1) - f k) j))
        (Finset.mem_univ i))
  have hcoord : Tendsto (fun k => f (k + 1) i - f k i) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.sqrt_sq_eq_abs] using hsq.sqrt)
  simpa using ((tendsto_pi_nhds.mp hsucc) i).sub (hcoord.comp hpsi)

private lemma admmIter_subseq_prev_tendsto [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ)
    {lam1 lam2 sigma : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2)
    (hsigma : smoothConst D lam2 ≤ sigma) (w0 : (m → ℝ) × (m → ℝ) × (m → ℝ))
    {yStar xStar uStar : m → ℝ}
    (hcluster : MapClusterPt (yStar, xStar, uStar) atTop (admmIter z D lam1 lam2 sigma w0)) :
    ∃ psi : ℕ → ℕ,
      Tendsto (fun j => (admmIter z D lam1 lam2 sigma w0 (psi j + 1)).1) atTop (𝓝 yStar) ∧
      Tendsto (fun j => (admmIter z D lam1 lam2 sigma w0 (psi j + 1)).2.1) atTop (𝓝 xStar) ∧
      Tendsto (fun j => (admmIter z D lam1 lam2 sigma w0 (psi j + 1)).2.2) atTop (𝓝 uStar) ∧
      Tendsto (fun j => (admmIter z D lam1 lam2 sigma w0 (psi j)).1) atTop (𝓝 yStar) ∧
      Tendsto (fun j => (admmIter z D lam1 lam2 sigma w0 (psi j)).2.1) atTop (𝓝 xStar) ∧
      Tendsto (fun j => (admmIter z D lam1 lam2 sigma w0 (psi j)).2.2) atTop (𝓝 uStar) := by
  obtain ⟨_, hx_diff, hu_diff, hy_diff⟩ :=
    admmIter_bounded_and_step_tendsto_zero z D hlam1 hlam2 hsigma w0
  obtain ⟨phi, hphi_mono, hphi_tend⟩ := subseq_tendsto_of_neBot hcluster
  let psi : ℕ → ℕ := fun j => phi (j + 1) - 1
  have hpsi : Tendsto psi atTop atTop := tendsto_atTop_atTop_of_monotone (fun a b hab => by
      have h1 : phi (a + 1) ≤ phi (b + 1) := hphi_mono.monotone (Nat.add_le_add_right hab 1)
      dsimp only [psi]; omega)
    (fun b => ⟨b, by
      have h1 : b + 1 ≤ phi (b + 1) := hphi_mono.id_le (b + 1); dsimp only [psi]; omega⟩)
  have hsucc_idx : ∀ j : ℕ, psi j + 1 = phi (j + 1) := fun j => by
    have h1 : 1 ≤ phi 1 := hphi_mono.id_le 1
    have h2 : phi 1 ≤ phi (j + 1) := hphi_mono.monotone (Nat.succ_le_succ (Nat.zero_le j))
    dsimp only [psi]; omega
  have hsucc : Tendsto (fun j => admmIter z D lam1 lam2 sigma w0 (psi j + 1))
      atTop (𝓝 (yStar, xStar, uStar)) := by
    simp only [hsucc_idx]; exact hphi_tend.comp (tendsto_add_atTop_nat 1)
  have hy1 := (continuous_fst.tendsto _).comp hsucc
  have hx1 := (continuous_fst.comp continuous_snd).tendsto _ |>.comp hsucc
  have hu1 := (continuous_snd.comp continuous_snd).tendsto _ |>.comp hsucc
  exact ⟨psi, hy1, hx1, hu1,
    tendsto_prev_of_step_tendsto_zero (f := fun k => (admmIter z D lam1 lam2 sigma w0 k).1)
      hpsi hy1 hy_diff,
    tendsto_prev_of_step_tendsto_zero (f := fun k => (admmIter z D lam1 lam2 sigma w0 k).2.1)
      hpsi hx1 hx_diff,
    tendsto_prev_of_step_tendsto_zero (f := fun k => (admmIter z D lam1 lam2 sigma w0 k).2.2)
      hpsi hu1 hu_diff⟩

private lemma admmIter_clusterPt_primal_grad [DecidableEq m]
    (z : p → ℝ) (D : Matrix p m ℝ) {lam1 lam2 sigma : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2) (hsigma : smoothConst D lam2 ≤ sigma)
    (w0 : (m → ℝ) × (m → ℝ) × (m → ℝ)) {yStar xStar uStar : m → ℝ}
    (hcluster : MapClusterPt (yStar, xStar, uStar) atTop (admmIter z D lam1 lam2 sigma w0)) :
    yStar = xStar ∧ gradHSmoothVec z D lam2 xStar + uStar = 0 := by
  have hr : 0 < smoothConst D lam2 := smoothConst_pos D hlam2
  have hsigma_pos : 0 < sigma := by linarith
  have hpos : 0 < lam2 + sigma := by linarith
  obtain ⟨psi, hy_succ_tend, hx_succ_tend, hu_succ_tend, _, _, hu_prev_tend⟩ :=
    admmIter_subseq_prev_tendsto z D hlam1 hlam2 hsigma w0 hcluster
  refine ⟨?_, ?_⟩
  · ext i; have hlim1 := (tendsto_pi_nhds.mp hu_succ_tend) i
    have hlim2 := ((tendsto_pi_nhds.mp hu_prev_tend) i).add
      ((((tendsto_pi_nhds.mp hx_succ_tend) i).sub ((tendsto_pi_nhds.mp hy_succ_tend) i)).const_mul
        sigma)
    have hsub0 : xStar i - yStar i = 0 :=
      (mul_eq_zero.mp (by linarith [tendsto_nhds_unique hlim1 hlim2] :
        sigma * (xStar i - yStar i) = 0)).resolve_left hsigma_pos.ne'
    linarith
  · have hcont : Continuous (gradHSmoothVec z D lam2) := Continuous.sub
      (continuous_pi fun i => by simp only [Matrix.mulVec, dotProduct]; fun_prop) continuous_const
    have h1 : Tendsto
        (fun j => gradHSmoothVec z D lam2 (admmIter z D lam1 lam2 sigma w0 (psi j + 1)).2.1)
        atTop (𝓝 (gradHSmoothVec z D lam2 xStar)) := (hcont.tendsto xStar).comp hx_succ_tend
    have heq_seq : (fun j => gradHSmoothVec z D lam2
        (admmIter z D lam1 lam2 sigma w0 (psi j + 1)).2.1) =
        fun j => -(admmIter z D lam1 lam2 sigma w0 (psi j + 1)).2.2 := funext fun j => by
      rw [admmIter_u_succ_eq_neg_grad z D lam1 hpos w0 (psi j), neg_neg]
    rw [heq_seq] at h1
    ext i; have hi := congr_fun (tendsto_nhds_unique h1 hu_succ_tend.neg) i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith

private lemma admmIter_clusterPt_y_cases [DecidableEq m]
    (z : p → ℝ) (D : Matrix p m ℝ) {lam1 lam2 sigma : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2) (hsigma : smoothConst D lam2 ≤ sigma)
    (w0 : (m → ℝ) × (m → ℝ) × (m → ℝ)) {yStar xStar uStar : m → ℝ}
    (hcluster : MapClusterPt (yStar, xStar, uStar) atTop (admmIter z D lam1 lam2 sigma w0))
    (i : m) :
    (|(xStar + sigma⁻¹ • uStar) i| < Real.sqrt (2 * lam1 / sigma) → yStar i = 0) ∧
    (Real.sqrt (2 * lam1 / sigma) < |(xStar + sigma⁻¹ • uStar) i| →
      yStar i = (xStar + sigma⁻¹ • uStar) i) ∧
    (yStar i = 0 ∨ yStar i = (xStar + sigma⁻¹ • uStar) i) := by
  obtain ⟨psi, hy_succ_tend, _, _, _, hx_prev, hu_prev⟩ :=
    admmIter_subseq_prev_tendsto z D hlam1 hlam2 hsigma w0 hcluster
  have hy_tend := (tendsto_pi_nhds.mp hy_succ_tend) i
  set t := Real.sqrt (2 * lam1 / sigma); set cStar := xStar + sigma⁻¹ • uStar
  have hc_tend : Tendsto (fun j => ((admmIter z D lam1 lam2 sigma w0 (psi j)).2.1 +
      sigma⁻¹ • (admmIter z D lam1 lam2 sigma w0 (psi j)).2.2) i) atTop (𝓝 (cStar i)) := by
    simpa [cStar] using ((tendsto_pi_nhds.mp hx_prev) i).add
      (((tendsto_pi_nhds.mp hu_prev) i).const_mul sigma⁻¹)
  refine ⟨fun hlt => ?_, fun hgt => ?_, ?_⟩
  · have hev : ∀ᶠ j in atTop, |(admmIter z D lam1 lam2 sigma w0 (psi j)).2.1 i +
        sigma⁻¹ * (admmIter z D lam1 lam2 sigma w0 (psi j)).2.2 i| ≤ t :=
      (hc_tend.abs.eventually (Iio_mem_nhds hlt)).mono fun _ hj => le_of_lt hj
    have hev0 : ∀ᶠ j in atTop, (admmIter z D lam1 lam2 sigma w0 (psi j + 1)).1 i = 0 :=
      hev.mono fun j hj => by
        change admmYStep lam1 sigma (admmIter z D lam1 lam2 sigma w0 (psi j)).2.1
          (admmIter z D lam1 lam2 sigma w0 (psi j)).2.2 i = 0
        rw [admmYStep_apply, hardThresholdVec_apply]
        exact ite_eq_left_iff.mpr fun hn => False.elim (hn hj)
    exact tendsto_nhds_unique hy_tend (tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm))
  · have hev : ∀ᶠ j in atTop, t < |(admmIter z D lam1 lam2 sigma w0 (psi j)).2.1 i +
        sigma⁻¹ * (admmIter z D lam1 lam2 sigma w0 (psi j)).2.2 i| :=
      hc_tend.abs.eventually (Ioi_mem_nhds hgt)
    have hevc : ∀ᶠ j in atTop, (admmIter z D lam1 lam2 sigma w0 (psi j + 1)).1 i =
        ((admmIter z D lam1 lam2 sigma w0 (psi j)).2.1 +
          sigma⁻¹ • (admmIter z D lam1 lam2 sigma w0 (psi j)).2.2) i :=
      hev.mono fun j hj => by
        change admmYStep lam1 sigma (admmIter z D lam1 lam2 sigma w0 (psi j)).2.1
          (admmIter z D lam1 lam2 sigma w0 (psi j)).2.2 i = _
        rw [admmYStep_apply, hardThresholdVec_apply]
        exact ite_eq_right_iff.mpr fun hp => False.elim (not_lt_of_ge hp hj)
    exact tendsto_nhds_unique hy_tend (hc_tend.congr' (hevc.mono fun _ h => h.symm))
  · by_contra hneither; push Not at hneither; rcases hneither with ⟨hne0, hnec⟩
    set eps := min |yStar i| |yStar i - cStar i| / 2
    have heps : 0 < eps := by
      have h1 := abs_pos.mpr hne0; have h2 := abs_pos.mpr (sub_ne_zero.mpr hnec); positivity
    obtain ⟨J1, hJ1⟩ := (Metric.tendsto_atTop.mp hy_tend) eps heps
    obtain ⟨J2, hJ2⟩ := (Metric.tendsto_atTop.mp hc_tend) eps heps
    set J := max J1 J2; have hyJ := hJ1 J (le_max_left _ _); have hcJ := hJ2 J (le_max_right _ _)
    rw [Real.dist_eq] at hyJ hcJ
    have heps1 : eps < |yStar i| := by
      have h1 := abs_pos.mpr hne0; have h2 := min_le_left |yStar i| |yStar i - cStar i|
      dsimp only [eps]; linarith
    have heps2 : 2 * eps ≤ |yStar i - cStar i| := by
      have h2 := min_le_right |yStar i| |yStar i - cStar i|; dsimp only [eps]; linarith
    have hchoice : (admmIter z D lam1 lam2 sigma w0 (psi J + 1)).1 i = 0 ∨
        (admmIter z D lam1 lam2 sigma w0 (psi J + 1)).1 i =
          ((admmIter z D lam1 lam2 sigma w0 (psi J)).2.1 +
            sigma⁻¹ • (admmIter z D lam1 lam2 sigma w0 (psi J)).2.2) i := by
      change admmYStep lam1 sigma (admmIter z D lam1 lam2 sigma w0 (psi J)).2.1
        (admmIter z D lam1 lam2 sigma w0 (psi J)).2.2 i = 0 ∨
        admmYStep lam1 sigma (admmIter z D lam1 lam2 sigma w0 (psi J)).2.1
          (admmIter z D lam1 lam2 sigma w0 (psi J)).2.2 i = _
      rw [admmYStep_apply, hardThresholdVec_apply]
      split_ifs <;> simp
    rcases hchoice with h0 | hcJ_eq
    · rw [h0, zero_sub, abs_neg] at hyJ; linarith
    · rw [hcJ_eq, abs_sub_comm] at hyJ
      linarith [abs_sub_le (yStar i) (((admmIter z D lam1 lam2 sigma w0 (psi J)).2.1 +
        sigma⁻¹ • (admmIter z D lam1 lam2 sigma w0 (psi J)).2.2) i) (cStar i)]

/-- Theorem 3.1: for $\lambda_1 \ge 0$, $\lambda_2 > 0$, and $\sigma \ge r = \|D^\top D\|_2 +
\lambda_2$, every accumulation point $(\mathbf{y}^*, \mathbf{x}^*, \mathbf{u}^*)$ of Algorithm 1
is primal feasible ($\mathbf{y}^* = \mathbf{x}^*$), a KKT point of Eq. (3), a P-stationary
point for every $0 < \alpha < \sigma^{-1}$ (and at $\alpha = \sigma^{-1}$ when $\lambda_1 = 0$ or
no coordinate sits at the hard-threshold tie), and a strict local minimizer. -/
theorem admmIter_clusterPt_isKKT_isPStationary_isStrictLocalMin [DecidableEq m]
    (z : p → ℝ) (D : Matrix p m ℝ) {lam1 lam2 sigma : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2) (hsigma : smoothConst D lam2 ≤ sigma)
    (w0 : (m → ℝ) × (m → ℝ) × (m → ℝ)) {yStar xStar uStar : m → ℝ}
    (hcluster : MapClusterPt (yStar, xStar, uStar) atTop (admmIter z D lam1 lam2 sigma w0)) :
    yStar = xStar ∧
    IsKKTPoint (colMat z) D lam1 lam2 (colMat yStar) (colMat xStar) (colMat uStar) ∧
    (∀ alpha : ℝ, 0 < alpha → alpha < sigma⁻¹ →
      IsPStationary (colMat z) D lam1 lam2 alpha (colMat yStar) (colMat xStar) (colMat uStar)) ∧
    ((lam1 = 0 ∨ ∀ i : m, |(xStar + sigma⁻¹ • uStar) i| ≠ Real.sqrt (2 * lam1 / sigma)) →
      IsPStationary (colMat z) D lam1 lam2 sigma⁻¹
        (colMat yStar) (colMat xStar) (colMat uStar)) ∧
    (∃ delta > 0, ∀ X : Matrix m Unit ℝ,
      (∀ i j, |X i j - colMat xStar i j| < delta) → 0 < frobNormSq (X - colMat xStar) →
      oenscSplitObj (colMat z) D lam1 lam2 (colMat yStar) (colMat xStar) <
        oenscSplitObj (colMat z) D lam1 lam2 X X) := by
  have hr : 0 < smoothConst D lam2 := smoothConst_pos D hlam2
  have hsigma_pos : 0 < sigma := by linarith
  obtain ⟨hyx, hgrad_vec⟩ := admmIter_clusterPt_primal_grad z D hlam1 hlam2 hsigma w0 hcluster
  have hcoord_cases := admmIter_clusterPt_y_cases z D hlam1 hlam2 hsigma w0 hcluster
  set t := Real.sqrt (2 * lam1 / sigma); set cStar := xStar + sigma⁻¹ • uStar
  have hu_supp : ∀ i : m, yStar i ≠ 0 → uStar i = 0 := fun i hyi => by
    rcases (hcoord_cases i).2.2 with h0 | hc_eq
    · exact False.elim (hyi h0)
    · have hyx_i : yStar i = xStar i := congr_fun hyx i
      simp only [cStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc_eq
      exact (mul_eq_zero.mp (by linarith : sigma⁻¹ * uStar i = 0)).resolve_left
        (inv_ne_zero hsigma_pos.ne')
  have hKKT : IsKKTPoint (colMat z) D lam1 lam2 (colMat yStar) (colMat xStar) (colMat uStar) := by
    have hgrad_mat : gradHSmooth (colMat z) D lam2 (colMat xStar) + colMat uStar = 0 := by
      rw [← colMat_gradHSmoothVec, ← colMat_add, hgrad_vec]; ext i j; cases j; rfl
    have hyx_mat : colMat yStar = colMat xStar := by rw [hyx]
    by_cases hlam1_0 : lam1 = 0
    · rw [isKKTPoint_iff]
      have hu0 : uStar = 0 := by
        ext i; have ht0 : t = 0 := by simp [t, hlam1_0]
        by_cases hy0 : yStar i = 0
        · by_contra hu_ne
          have hci : cStar i ≠ 0 := by
            simp only [cStar, ← congr_fun hyx i, hy0, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              zero_add, ne_eq, mul_eq_zero, inv_eq_zero, hsigma_pos.ne', false_or]
            exact hu_ne
          have h1 := (hcoord_cases i).2.1 (by rw [ht0]; exact abs_pos.mpr hci)
          rw [hy0] at h1; exact hci h1.symm
        · exact hu_supp i hy0
      refine ⟨⟨0, (inL0Subdiff_iff _ _).mpr fun _ _ _ => rfl, ?_⟩, hgrad_mat, hyx_mat⟩
      ext i j; cases j; simp [hu0, hlam1_0]
    · rw [isKKTPoint_iff_inL0Subdiff (colMat z) D hlam1_0, inL0Subdiff_iff]
      refine ⟨fun i j hyij => ?_, hgrad_mat, hyx_mat⟩
      cases j; simp only [colMat_apply] at hyij ⊢; exact hu_supp i hyij
  have hP_lt : ∀ alpha : ℝ, 0 < alpha → alpha < sigma⁻¹ →
      IsPStationary (colMat z) D lam1 lam2 alpha (colMat yStar) (colMat xStar) (colMat uStar) := by
    intro alpha halpha halpha_lt
    rw [← isPStationaryVec_iff_isPStationary z D (mul_nonneg halpha.le hlam1), isPStationaryVec_iff]
    refine ⟨?_, hgrad_vec, hyx⟩
    ext i; simp only [hardThresholdVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hy0 : yStar i = 0
    · have hcle : |cStar i| ≤ t := by
        by_contra hgt; push Not at hgt
        have h1 := (hcoord_cases i).2.1 hgt; rw [hy0] at h1
        exact (abs_pos.mp (lt_of_le_of_lt (Real.sqrt_nonneg _) hgt)) h1.symm
      have hcsq : (sigma⁻¹ * uStar i) ^ 2 ≤ 2 * lam1 / sigma := by
        have hci : cStar i = sigma⁻¹ * uStar i := by simp [cStar, ← congr_fun hyx i, hy0]
        rw [← hci]; have hsq : |cStar i| ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcle 2
        rwa [sq_abs, Real.sq_sqrt (by positivity)] at hsq
      have hale : |yStar i + alpha * uStar i| ≤ Real.sqrt (2 * alpha * lam1) := by
        rw [hy0, zero_add]
        have hasig : alpha * sigma ≤ 1 := by
          have h1 := mul_lt_mul_of_pos_right halpha_lt hsigma_pos
          rw [inv_mul_cancel₀ hsigma_pos.ne'] at h1; exact h1.le
        have hu_sq : (uStar i) ^ 2 ≤ 2 * lam1 * sigma := by
          have h1 : (sigma⁻¹) ^ 2 * (uStar i) ^ 2 ≤ 2 * lam1 / sigma := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg sigma)
          rw [show sigma ^ 2 * ((sigma⁻¹) ^ 2 * (uStar i) ^ 2) = (uStar i) ^ 2 by field_simp,
            show sigma ^ 2 * (2 * lam1 / sigma) = 2 * lam1 * sigma by field_simp] at h2
          exact h2
        have hsq : (alpha * uStar i) ^ 2 ≤ 2 * alpha * lam1 := by
          nlinarith [mul_le_mul_of_nonneg_left hu_sq (sq_nonneg alpha),
            mul_le_mul_of_nonneg_right hasig (by positivity : (0 : ℝ) ≤ 2 * alpha * lam1),
            show alpha ^ 2 * (2 * lam1 * sigma) = (alpha * sigma) * (2 * alpha * lam1) by ring]
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
      rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hale), hy0]
    · have hu0 : uStar i = 0 := hu_supp i hy0
      have hcge : t ≤ |cStar i| := by
        by_contra hlt; push Not at hlt; exact hy0 ((hcoord_cases i).1 hlt)
      have hgt_alpha : Real.sqrt (2 * alpha * lam1) < |yStar i + alpha * uStar i| := by
        have hci : cStar i = yStar i := by simp [cStar, ← congr_fun hyx i, hu0]
        rw [hu0, mul_zero, add_zero, ← hci]
        by_cases hlam1_0 : lam1 = 0
        · simp [hlam1_0, hci, abs_pos.mpr hy0]
        · have hlam1_pos : 0 < lam1 := lt_of_le_of_ne hlam1 (Ne.symm hlam1_0)
          refine lt_of_lt_of_le (Real.sqrt_lt_sqrt (by positivity) ?_) hcge
          rw [div_eq_mul_inv, show 2 * alpha * lam1 = (2 * lam1) * alpha by ring]
          exact mul_lt_mul_of_pos_left halpha_lt (by positivity)
      rw [ite_eq_right_iff.mpr fun hp => False.elim (not_lt_of_ge hp hgt_alpha),
        hu0, mul_zero, add_zero]
  have hP_eq :
      (lam1 = 0 ∨ ∀ i : m, |(xStar + sigma⁻¹ • uStar) i| ≠ Real.sqrt (2 * lam1 / sigma)) →
      IsPStationary (colMat z) D lam1 lam2 sigma⁻¹
        (colMat yStar) (colMat xStar) (colMat uStar) := by
    intro hcond
    rw [← isPStationaryVec_iff_isPStationary z D
      (mul_nonneg (inv_nonneg.mpr hsigma_pos.le) hlam1), isPStationaryVec_iff]
    refine ⟨?_, hgrad_vec, hyx⟩; ext i
    rw [show Real.sqrt (2 * sigma⁻¹ * lam1) = t by simp only [t, div_eq_mul_inv]; ring_nf,
      show yStar + sigma⁻¹ • uStar = cStar by rw [hyx]]
    rcases hcond with hlam1_0 | hnotie
    · have ht0 : t = 0 := by simp [t, hlam1_0]
      simp only [hardThresholdVec_apply, ht0]
      by_cases hci : cStar i = 0
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn (by simp [hci]))]
        rcases (hcoord_cases i).2.2 with h0 | hc; exacts [h0, hc.trans hci]
      · have hgt0 : 0 < |cStar i| := abs_pos.mpr hci
        rw [ite_eq_right_iff.mpr fun hp => False.elim (not_lt_of_ge hp hgt0)]
        exact (hcoord_cases i).2.1 (by rw [ht0]; exact hgt0)
    · simp only [hardThresholdVec_apply]
      rcases lt_or_gt_of_ne (hnotie i) with hlt | hgt
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hlt.le)]; exact (hcoord_cases i).1 hlt
      · rw [ite_eq_right_iff.mpr fun hp => False.elim (not_lt_of_ge hp hgt)]
        exact (hcoord_cases i).2.1 hgt
  exact ⟨hyx, hKKT, hP_lt, hP_eq, isPStationary_isStrictLocalMin_of_pos_lam2 (colMat z) D
    (inv_pos.mpr (by positivity)) hlam1 hlam2 (hP_lt (2 * sigma)⁻¹
      (inv_pos.mpr (by positivity)) (inv_strictAnti₀ hsigma_pos (by linarith)))⟩

end ConvergenceTheorem

section OnlineAlgorithms
/-- Convert a tuple of `m` atoms in `ℝ^p` into a dictionary matrix `Matrix (Fin p) (Fin m) ℝ`. -/
@[expose, nolint defsWithUnderscore]
def atomsToDict {p m : ℕ} (atoms : Fin m → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin m) ℝ := Matrix.of fun r l => atoms l r
/-- Entrywise evaluation of `atomsToDict`. -/
@[simp] theorem atomsToDict_apply {p m : ℕ} (atoms : Fin m → EuclideanSpace ℝ (Fin p))
    (r : Fin p) (l : Fin m) : atomsToDict atoms r l = atoms l r := rfl
/-- Convert a dictionary matrix `Matrix (Fin p) (Fin m) ℝ` into a tuple of `m` atoms in `ℝ^p`. -/
@[expose, nolint defsWithUnderscore]
def dictToAtoms {p m : ℕ} (D : Matrix (Fin p) (Fin m) ℝ) :
    Fin m → EuclideanSpace ℝ (Fin p) := fun l => WithLp.toLp 2 (fun r => D r l)
/-- Entrywise evaluation of `dictToAtoms`. -/
@[simp] theorem dictToAtoms_apply {p m : ℕ} (D : Matrix (Fin p) (Fin m) ℝ) (l : Fin m) :
    dictToAtoms D l = WithLp.toLp 2 (fun r => D r l) := rfl
/-- `dictToAtoms` is left-inverse to `atomsToDict`. -/
@[simp] theorem dictToAtoms_atomsToDict {p m : ℕ} (atoms : Fin m → EuclideanSpace ℝ (Fin p)) :
    dictToAtoms (atomsToDict atoms) = atoms := by ext l r; rfl
/-- `atomsToDict` is left-inverse to `dictToAtoms`. -/
@[simp] theorem atomsToDict_dictToAtoms {p m : ℕ} (D : Matrix (Fin p) (Fin m) ℝ) :
    atomsToDict (dictToAtoms D) = D := by ext r l; rfl
/-- Outlier predicate in Algorithm 3: $\min_l \|\mathbf{z} - \mathbf{d}_l\|_2^2 \ge
\delta^2$, i.e., every atom of `D` has squared Euclidean distance at least $\delta^2$ from `z`. -/
@[nolint defsWithUnderscore]
def IsOutlierAtom {p m : ℕ} (D : Matrix (Fin p) (Fin m) ℝ) (delta : ℝ) (z : Fin p → ℝ) : Prop :=
  ∀ l : Fin m, delta ^ 2 ≤ ∑ r : Fin p, (z r - D r l) ^ 2
/-- Equivalence characterization for `IsOutlierAtom`. -/
theorem isOutlierAtom_iff {p m : ℕ} (D : Matrix (Fin p) (Fin m) ℝ) (delta : ℝ) (z : Fin p → ℝ) :
    IsOutlierAtom D delta z ↔ ∀ l : Fin m, delta ^ 2 ≤ ∑ r : Fin p, (z r - D r l) ^ 2 := Iff.rfl
/-- Algorithm 4 (OENSC with initial support points): initializes the dictionary
via `k_init` iterations of Algorithm 2 (`ccpSupportIter`) and runs Algorithm 1 (`admmIter`) on
each incoming stream sample `t`. -/
@[nolint defsWithUnderscore]
noncomputable def oenscStaticRun {p m n₀ : ℕ} (Z_init : Fin n₀ → EuclideanSpace ℝ (Fin p))
    (D_init : Fin m → EuclideanSpace ℝ (Fin p)) (k_init : ℕ) (lam1 lam2 sigma : ℝ)
    (zStream : ℕ → Fin p → ℝ) (wInit : ℕ → (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ))
    (t k : ℕ) : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) :=
  admmIter (zStream t) (atomsToDict (ccpSupportIter Z_init D_init k_init))
    lam1 lam2 sigma (wInit t) k
/-- Initial state `(D, count, Zhat) = (D₀, 0, D₀)` of Algorithm 3. -/
@[expose, nolint defsWithUnderscore]
def oenscDynamicInit {p m : ℕ} (D₀ : Matrix (Fin p) (Fin m) ℝ) :
    Matrix (Fin p) (Fin m) ℝ × ℕ × List (EuclideanSpace ℝ (Fin p)) :=
  (D₀, 0, List.ofFn (dictToAtoms D₀))
/-- Single dictionary-and-buffer update step in Algorithm 3 (OENSC-S). -/
@[nolint defsWithUnderscore]
noncomputable def oenscDynamicStep {p m : ℕ} (delta : ℝ) (mm k_ccp : ℕ)
    (st : Matrix (Fin p) (Fin m) ℝ × ℕ × List (EuclideanSpace ℝ (Fin p)))
    (z : Fin p → ℝ) : Matrix (Fin p) (Fin m) ℝ × ℕ × List (EuclideanSpace ℝ (Fin p)) :=
  let D := st.1; let count := st.2.1; let Zhat := st.2.2
  @ite _ (IsOutlierAtom D delta z) (Classical.propDecidable _)
    (let count' := count + 1; let Zhat' := Zhat ++ [WithLp.toLp 2 z]
     if count' % mm = 0 then
       let D' := atomsToDict
         (ccpSupportIter (fun idx : Fin Zhat'.length => Zhat'[idx]) (dictToAtoms D) k_ccp)
       (D', 0, List.ofFn (dictToAtoms D'))
     else (D, count', Zhat'))
    (D, count, Zhat)
/-- When `z` is not an outlier relative to `st.1`, `oenscDynamicStep` leaves the state unchanged. -/
theorem oenscDynamicStep_nonOutlier {p m : ℕ} (delta : ℝ) (mm k_ccp : ℕ)
    (st : Matrix (Fin p) (Fin m) ℝ × ℕ × List (EuclideanSpace ℝ (Fin p)))
    {z : Fin p → ℝ} (hnot : ¬ IsOutlierAtom st.1 delta z) :
    oenscDynamicStep delta mm k_ccp st z = st := by
  classical
  rcases st with ⟨D, count, Zhat⟩; simp only [oenscDynamicStep]
  exact ite_eq_right_iff.mpr fun hp => False.elim (hnot hp)
/-- When `z` is an outlier and `(st.2.1 + 1) % mm ≠ 0`, `oenscDynamicStep` increments `count`
and appends `z` to `Zhat` without updating `D`. -/
theorem oenscDynamicStep_outlier_no_reset {p m : ℕ} (delta : ℝ) (mm k_ccp : ℕ)
    (st : Matrix (Fin p) (Fin m) ℝ × ℕ × List (EuclideanSpace ℝ (Fin p)))
    {z : Fin p → ℝ} (hout : IsOutlierAtom st.1 delta z) (hmod : (st.2.1 + 1) % mm ≠ 0) :
    oenscDynamicStep delta mm k_ccp st z = (st.1, st.2.1 + 1, st.2.2 ++ [WithLp.toLp 2 z]) := by
  classical
  rcases st with ⟨D, count, Zhat⟩; simp only [oenscDynamicStep]
  rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hout),
    ite_eq_right_iff.mpr fun hp => False.elim (hmod hp)]
/-- When `z` is an outlier and `(st.2.1 + 1) % mm = 0`, `oenscDynamicStep` updates `D` via
Algorithm 2 (`ccpSupportIter`) on `Zhat ++ [z]` and resets `count = 0` and `Zhat = D'`. -/
theorem oenscDynamicStep_outlier_reset {p m : ℕ} (delta : ℝ) (mm k_ccp : ℕ)
    (st : Matrix (Fin p) (Fin m) ℝ × ℕ × List (EuclideanSpace ℝ (Fin p)))
    {z : Fin p → ℝ} (hout : IsOutlierAtom st.1 delta z) (hmod : (st.2.1 + 1) % mm = 0) :
    let Zhat' := st.2.2 ++ [WithLp.toLp 2 z]
    let D' := atomsToDict
      (ccpSupportIter (fun idx : Fin Zhat'.length => Zhat'[idx]) (dictToAtoms st.1) k_ccp)
    oenscDynamicStep delta mm k_ccp st z = (D', 0, List.ofFn (dictToAtoms D')) := by
  classical
  rcases st with ⟨D, count, Zhat⟩; simp only [oenscDynamicStep]
  rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hout),
    ite_eq_left_iff.mpr fun hn => False.elim (hn hmod)]
/-- Sequence of `(D_t, count_t, Zhat_t)` states generated by Algorithm 3. -/
@[expose, nolint defsWithUnderscore]
noncomputable def oenscDynamicStates {p m : ℕ} (D₀ : Matrix (Fin p) (Fin m) ℝ)
    (delta : ℝ) (mm k_ccp : ℕ) (zStream : ℕ → Fin p → ℝ) :
    ℕ → Matrix (Fin p) (Fin m) ℝ × ℕ × List (EuclideanSpace ℝ (Fin p))
  | 0 => oenscDynamicInit D₀
  | t + 1 => oenscDynamicStep delta mm k_ccp (oenscDynamicStates D₀ delta mm k_ccp zStream t)
      (zStream t)
/-- Zero-step evaluation of `oenscDynamicStates`. -/
@[simp] theorem oenscDynamicStates_zero {p m : ℕ} (D₀ : Matrix (Fin p) (Fin m) ℝ)
    (delta : ℝ) (mm k_ccp : ℕ) (zStream : ℕ → Fin p → ℝ) :
    oenscDynamicStates D₀ delta mm k_ccp zStream 0 = oenscDynamicInit D₀ := rfl
/-- Successor evaluation of `oenscDynamicStates`. -/
@[simp] theorem oenscDynamicStates_succ {p m : ℕ} (D₀ : Matrix (Fin p) (Fin m) ℝ)
    (delta : ℝ) (mm k_ccp : ℕ) (zStream : ℕ → Fin p → ℝ) (t : ℕ) :
    oenscDynamicStates D₀ delta mm k_ccp zStream (t + 1) =
      oenscDynamicStep delta mm k_ccp (oenscDynamicStates D₀ delta mm k_ccp zStream t)
        (zStream t) := rfl
/-- Dictionary active at stream sample `t` in Algorithm 3. -/
@[nolint defsWithUnderscore]
noncomputable def oenscDynamicDict {p m : ℕ} (D₀ : Matrix (Fin p) (Fin m) ℝ)
    (delta : ℝ) (mm k_ccp : ℕ) (zStream : ℕ → Fin p → ℝ) (t : ℕ) : Matrix (Fin p) (Fin m) ℝ :=
  (oenscDynamicStates D₀ delta mm k_ccp zStream (t + 1)).1
/-- Algorithm 3 (OENSC-S): inner ADMM iterates for stream sample `t` using the
selectively updated dictionary `oenscDynamicDict D₀ delta mm k_ccp zStream t`. -/
@[nolint defsWithUnderscore]
noncomputable def oenscDynamicRun {p m : ℕ} (D₀ : Matrix (Fin p) (Fin m) ℝ)
    (delta : ℝ) (mm k_ccp : ℕ) (lam1 lam2 sigma : ℝ) (zStream : ℕ → Fin p → ℝ)
    (wInit : ℕ → (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)) (t k : ℕ) :
    (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) :=
  admmIter (zStream t) (oenscDynamicDict D₀ delta mm k_ccp zStream t) lam1 lam2 sigma (wInit t) k
/-- State invariants of Algorithm 3: at every time step $t$, the buffer
$\hat{Z}_t$ has length $m + \mathrm{count}_t$, and whenever $mm > 0$, $\mathrm{count}_t < mm$. -/
theorem oenscDynamic_invariant {p m : ℕ} (D₀ : Matrix (Fin p) (Fin m) ℝ)
    (delta : ℝ) (mm k_ccp : ℕ) (zStream : ℕ → Fin p → ℝ) (t : ℕ) :
    let st := oenscDynamicStates D₀ delta mm k_ccp zStream t
    st.2.2.length = m + st.2.1 ∧ (0 < mm → st.2.1 < mm) := by
  induction t with
  | zero => simp [oenscDynamicInit]
  | succ t ih =>
    rcases ih with ⟨hlen, hcnt⟩; set st := oenscDynamicStates D₀ delta mm k_ccp zStream t
    rw [oenscDynamicStates_succ]
    by_cases hout : IsOutlierAtom st.1 delta (zStream t)
    · by_cases hmod : (st.2.1 + 1) % mm = 0
      · have hreset := oenscDynamicStep_outlier_reset delta mm k_ccp st hout hmod
        dsimp only at hreset; rw [hreset]; simp
      · rw [oenscDynamicStep_outlier_no_reset delta mm k_ccp st hout hmod]
        simp only [List.length_append, List.length_singleton]
        refine ⟨by omega, fun hmm => ?_⟩
        have hlt := hcnt hmm
        refine lt_of_le_of_ne (by omega) fun heq => hmod ?_
        rw [heq, Nat.mod_self]
    · rw [oenscDynamicStep_nonOutlier delta mm k_ccp st hout]; exact ⟨hlen, hcnt⟩
/-- Convergence of Algorithm 4 (OENSC with initial support points): for every
stream sample $t$, if $\lambda_1 \ge 0$, $\lambda_2 > 0$, and $\sigma \ge r(D_0)$, every
accumulation point of the inner Algorithm 1 iterates is a KKT point, P-stationary point, and
strict local minimizer of the sample problem. -/
theorem oenscStaticRun_sample_convergence {p m n₀ : ℕ}
    (Z_init : Fin n₀ → EuclideanSpace ℝ (Fin p)) (D_init : Fin m → EuclideanSpace ℝ (Fin p))
    (k_init : ℕ) {lam1 lam2 sigma : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2)
    (hsigma : smoothConst (atomsToDict (ccpSupportIter Z_init D_init k_init)) lam2 ≤ sigma)
    (zStream : ℕ → Fin p → ℝ) (wInit : ℕ → (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)) (t : ℕ)
    {yStar xStar uStar : Fin m → ℝ}
    (hcluster : MapClusterPt (yStar, xStar, uStar) atTop
      (oenscStaticRun Z_init D_init k_init lam1 lam2 sigma zStream wInit t)) :
    let D₀ := atomsToDict (ccpSupportIter Z_init D_init k_init)
    yStar = xStar ∧
    IsKKTPoint (colMat (zStream t)) D₀ lam1 lam2 (colMat yStar) (colMat xStar) (colMat uStar) ∧
    (∀ alpha : ℝ, 0 < alpha → alpha < sigma⁻¹ →
      IsPStationary (colMat (zStream t)) D₀ lam1 lam2 alpha
        (colMat yStar) (colMat xStar) (colMat uStar)) ∧
    (∃ delta > 0, ∀ X : Matrix (Fin m) Unit ℝ,
      (∀ i j, |X i j - colMat xStar i j| < delta) → 0 < frobNormSq (X - colMat xStar) →
      oenscSplitObj (colMat (zStream t)) D₀ lam1 lam2 (colMat yStar) (colMat xStar) <
        oenscSplitObj (colMat (zStream t)) D₀ lam1 lam2 X X) := by
  intro D₀; have h := admmIter_clusterPt_isKKT_isPStationary_isStrictLocalMin
    (zStream t) D₀ hlam1 hlam2 hsigma (wInit t) hcluster
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
/-- Convergence of Algorithm 3 (OENSC-S with selective dictionary updates): for
every stream sample $t$, if $\lambda_1 \ge 0$, $\lambda_2 > 0$, and $\sigma \ge r(D_{t+1})$,
every accumulation point of the inner Algorithm 1 iterates is a KKT point, P-stationary point, and
strict local minimizer of the sample problem with active dictionary $D_{t+1}$. -/
theorem oenscDynamicRun_sample_convergence {p m : ℕ}
    (D₀ : Matrix (Fin p) (Fin m) ℝ) (delta : ℝ) (mm k_ccp : ℕ)
    {lam1 lam2 sigma : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2)
    (zStream : ℕ → Fin p → ℝ) (wInit : ℕ → (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)) (t : ℕ)
    (hsigma : smoothConst (oenscDynamicDict D₀ delta mm k_ccp zStream t) lam2 ≤ sigma)
    {yStar xStar uStar : Fin m → ℝ}
    (hcluster : MapClusterPt (yStar, xStar, uStar) atTop
      (oenscDynamicRun D₀ delta mm k_ccp lam1 lam2 sigma zStream wInit t)) :
    let Dt := oenscDynamicDict D₀ delta mm k_ccp zStream t
    yStar = xStar ∧
    IsKKTPoint (colMat (zStream t)) Dt lam1 lam2 (colMat yStar) (colMat xStar) (colMat uStar) ∧
    (∀ alpha : ℝ, 0 < alpha → alpha < sigma⁻¹ →
      IsPStationary (colMat (zStream t)) Dt lam1 lam2 alpha
        (colMat yStar) (colMat xStar) (colMat uStar)) ∧
    (∃ eps > 0, ∀ X : Matrix (Fin m) Unit ℝ,
      (∀ i j, |X i j - colMat xStar i j| < eps) → 0 < frobNormSq (X - colMat xStar) →
      oenscSplitObj (colMat (zStream t)) Dt lam1 lam2 (colMat yStar) (colMat xStar) <
        oenscSplitObj (colMat (zStream t)) Dt lam1 lam2 X X) := by
  intro Dt; have h := admmIter_clusterPt_isKKT_isPStationary_isStrictLocalMin
    (zStream t) Dt hlam1 hlam2 hsigma (wInit t) hcluster
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
end OnlineAlgorithms
end Papers.arxiv_2412_07335
end
