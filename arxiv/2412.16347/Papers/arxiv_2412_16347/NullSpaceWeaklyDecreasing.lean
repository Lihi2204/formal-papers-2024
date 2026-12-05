module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Morandin, Dorothea Hinsen,
   "Dissipative energy functionals of passive linear time-varying systems", arXiv:2412.16347,
   https://arxiv.org/abs/2412.16347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16347.QLFactorization
public import Papers.arxiv_2412_16347.NullSpaceChain

/-!
# Null-Space Decomposition of Weakly Decreasing Matrix Functions (Section 5.1)

This module completes Section 5.1 of Riccardo Morandin and Dorothea Hinsen,
*Dissipative energy functionals of passive linear time-varying systems* (`arXiv:2412.16347`),
and publicly re-exports the block-form API, Theorem 5.1, and the time-varying `W^{1,1}_loc`
QL factorization from `QLFactorization` and `NullSpaceChain`, using only standard Lean axioms:

* Corollary 5.2 (`nullspaceDec_finite_rankDrops`, `nullspaceDec_explicit_basis`): finiteness of
  rank-drop points and explicit piecewise-constant null-space basis decomposition,
* Remark 5.3 (`nullspaceDec_subblock_auc`): restriction of the `AUC` property to the positive
  definite leading subblock on any constant-rank compact subinterval.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16347

open Filter Matrix MeasureTheory Set Topology
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal

/-! ### Corollary 5.2 (`cor:NSD_dec`) -/

/-- A locally constant function on an order-connected set of reals into `ℕ` is constant. -/
private theorem eq_of_locally_const_ordConnected {I : Set ℝ} (hI : I.OrdConnected)
    {f : ℝ → ℕ} (hloc : ∀ x ∈ I, ∀ᶠ y in 𝓝 x, f y = f x)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : f s = f t := by
  let U : Set ℝ := {x | ∀ᶠ y in 𝓝 x, f y = f s}
  let V : Set ℝ := {x | ∀ᶠ y in 𝓝 x, f y ≠ f s}
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx => hx.eventually_nhds
  have hV_open : IsOpen V := isOpen_iff_mem_nhds.mpr fun x hx => hx.eventually_nhds
  have hcover : I ⊆ U ∪ V := by
    intro x hx
    by_cases hfx : f x = f s
    · left
      filter_upwards [hloc x hx] with y hy
      exact hy.trans hfx
    · right
      filter_upwards [hloc x hx] with y hy
      exact fun heq => hfx (hy.symm.trans heq)
  have hdisj : Disjoint (I ∩ U) (I ∩ V) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, hxU⟩ ⟨_, hxV⟩
    exact hxV.self_of_nhds hxU.self_of_nhds
  have hsU : s ∈ I ∩ U := ⟨hs, hloc s hs⟩
  have hpre : IsPreconnected I := hI.isPreconnected
  have hsub : I ⊆ U := by
    by_contra hnot
    obtain ⟨x, hxI, hxnotU⟩ := Set.not_subset.mp hnot
    have hxV : x ∈ V := (hcover hxI).resolve_left hxnotU
    have hne := hpre U V hU_open hV_open hcover ⟨s, hs, hloc s hs⟩ ⟨x, hxI, hxV⟩
    obtain ⟨y, hyI, hyU, hyV⟩ := hne
    exact hyV.self_of_nhds hyU.self_of_nhds
  exact (hsub ht).self_of_nhds.symm

/-- The set of points in `T` where `t ↦ rank(Q(t))` is not locally constant is finite, and on
every order-connected subset `I ⊆ T \ S`, `rank(Q(t))` is constant. -/
theorem nullspaceDec_finite_rankDrops {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_psd : ∀ t ∈ T, (Q t).PosSemidef) (hQ_dec : IsWeaklyDecreasing T Q) :
    ∃ S : Finset ℝ, (S : Set ℝ) ⊆ T ∧
      ∀ I : Set ℝ, I.OrdConnected → I ⊆ T \ (S : Set ℝ) →
        ∀ s ∈ I, ∀ t ∈ I, (Q s).rank = (Q t).rank := by
  have hanti := nullspaceDec_rank_antitone hQ_psd hQ_dec
  let D : Set ℝ := {t ∈ T | ¬ (∀ᶠ s in 𝓝 t, (Q s).rank = (Q t).rank)}
  have hQ_auc : IsMatrixAUCLoc T Q :=
    ((weaklyDecreasing_iff_auc_and_deriv_nonpos hT
      (fun t ht => (hQ_psd t ht).isHermitian)).mp hQ_dec).1
  have hdrop : ∀ t ∈ D, ∃ r_m r_p : ℕ, r_p < r_m ∧
      (∀ᶠ s in 𝓝[<] t, (Q s).rank = r_m) ∧
      (∀ᶠ s in 𝓝[>] t, (Q s).rank = r_p) := by
    intro t ht
    obtain ⟨Qm, Qp, hQm, hQp⟩ := auc_exists_leftLim_rightLim hT hQ_auc ht.1
    obtain ⟨r_m, hrm, _⟩ := nullspaceDec_rank_tendsto_left hT hQ_psd hQ_dec ht.1 hQm
    have hrp := nullspaceDec_rank_tendsto_right hT hQ_psd hQ_dec ht.1 hQp
    have h1 : ∀ᶠ s in 𝓝[<] t, (Q s).rank = r_m :=
      tendsto_nhds.mp hrm {r_m} (isOpen_discrete _) rfl
    have h2 : ∀ᶠ s in 𝓝[>] t, (Q s).rank = Qp.rank :=
      tendsto_nhds.mp hrp {Qp.rank} (isOpen_discrete _) rfl
    have hle : Qp.rank ≤ r_m := by
      obtain ⟨a, haT, hat⟩ := hT.exists_lt_mem ht.1
      obtain ⟨b, hbT, htb⟩ := hT.exists_gt_mem ht.1
      obtain ⟨s₁, hs₁r, hs₁⟩ := (h1.and (Ioo_mem_nhdsLT hat)).exists
      obtain ⟨s₂, hs₂r, hs₂⟩ := (h2.and (Ioo_mem_nhdsGT htb)).exists
      have hs₁T : s₁ ∈ T := hT.Icc_subset haT ht.1 ⟨hs₁.1.le, hs₁.2.le⟩
      have hs₂T : s₂ ∈ T := hT.Icc_subset ht.1 hbT ⟨hs₂.1.le, hs₂.2.le⟩
      have h12 : (Q s₂).rank ≤ (Q s₁).rank := hanti hs₁T hs₂T (hs₁.2.trans hs₂.1).le
      omega
    have hlt : Qp.rank < r_m := by
      refine lt_of_le_of_ne hle fun heq => ht.2 ?_
      have hqt_le : (Q t).rank ≤ r_m := by
        obtain ⟨a, haT, hat⟩ := hT.exists_lt_mem ht.1
        obtain ⟨s₁, hs₁r, hs₁⟩ := (h1.and (Ioo_mem_nhdsLT hat)).exists
        have hs₁T : s₁ ∈ T := hT.Icc_subset haT ht.1 ⟨hs₁.1.le, hs₁.2.le⟩
        have h1t : (Q t).rank ≤ (Q s₁).rank := hanti hs₁T ht.1 hs₁.2.le
        omega
      have hqt_ge : Qp.rank ≤ (Q t).rank := by
        obtain ⟨b, hbT, htb⟩ := hT.exists_gt_mem ht.1
        obtain ⟨s₂, hs₂r, hs₂⟩ := (h2.and (Ioo_mem_nhdsGT htb)).exists
        have hs₂T : s₂ ∈ T := hT.Icc_subset ht.1 hbT ⟨hs₂.1.le, hs₂.2.le⟩
        have ht2 : (Q s₂).rank ≤ (Q t).rank := hanti ht.1 hs₂T hs₂.1.le
        omega
      have hqt_eq : (Q t).rank = r_m := by omega
      obtain ⟨δ₁, hδ₁, h1'⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h1)
      obtain ⟨δ₂, hδ₂, h2'⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h2)
      rw [Metric.eventually_nhds_iff]
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs => ?_⟩
      rcases lt_trichotomy s t with hst | rfl | hts
      · have hs1 : (Q s).rank = r_m := h1' (lt_of_lt_of_le hs (min_le_left _ _)) hst
        omega
      · rfl
      · have hs2 : (Q s).rank = Qp.rank := h2' (lt_of_lt_of_le hs (min_le_right _ _)) hts
        omega
    exact ⟨r_m, Qp.rank, hlt, h1, h2⟩
  have hD_fin : D.Finite := by
    by_contra hinf
    have hinf' : D.Infinite := hinf
    obtain ⟨s, hsD, hcard⟩ := hinf'.exists_subset_card_eq (n + 1)
    let emb : Fin (n + 1) ↪o ℝ := s.orderEmbOfFin hcard
    let f : Fin (n + 1) → ℝ := fun i => emb i
    have hf_mono : StrictMono f := emb.strictMono
    have hfD : ∀ i, f i ∈ D := fun i => hsD (by simp [f, emb])
    have hstep : ∀ i : Fin (n + 1), ∃ a b : ℝ, a ∈ T ∧ b ∈ T ∧ a < f i ∧ f i < b ∧
        (Q b).rank < (Q a).rank ∧
        (∀ h : 0 < i.1, (f ⟨i.1 - 1, by omega⟩ + f i) / 2 < a) ∧
        (∀ h : i.1 + 1 < n + 1, b < (f i + f ⟨i.1 + 1, h⟩) / 2) := by
      intro i
      obtain ⟨r_m, r_p, hlt, h1, h2⟩ := hdrop (f i) (hfD i)
      obtain ⟨a₀, ha₀T, ha₀⟩ := hT.exists_lt_mem (hfD i).1
      obtain ⟨b₀, hb₀T, hb₀⟩ := hT.exists_gt_mem (hfD i).1
      let lo : ℝ := if hi : 0 < i.1 then max a₀ ((f ⟨i.1 - 1, by omega⟩ + f i) / 2) else a₀
      let hi_r : ℝ :=
        if hi : i.1 + 1 < n + 1 then min b₀ ((f i + f ⟨i.1 + 1, hi⟩) / 2) else b₀
      have hlo_lt : lo < f i := by
        dsimp [lo]; split_ifs with hi
        · have hprev : f ⟨i.1 - 1, by omega⟩ < f i :=
            hf_mono (show (⟨i.1 - 1, by omega⟩ : Fin (n + 1)) < i by change i.1 - 1 < i.1; omega)
          exact max_lt ha₀ (by linarith)
        · exact ha₀
      have hhi_gt : f i < hi_r := by
        dsimp [hi_r]; split_ifs with hi
        · have hnext : f i < f ⟨i.1 + 1, hi⟩ :=
            hf_mono (show i < (⟨i.1 + 1, hi⟩ : Fin (n + 1)) by change i.1 < i.1 + 1; omega)
          exact lt_min hb₀ (by linarith)
        · exact hb₀
      obtain ⟨a, har, ha⟩ := (h1.and (Ioo_mem_nhdsLT hlo_lt)).exists
      obtain ⟨b, hbr, hb⟩ := (h2.and (Ioo_mem_nhdsGT hhi_gt)).exists
      have ha_ge : a₀ ≤ a := by
        have hlo_ge : a₀ ≤ lo := by dsimp [lo]; split_ifs <;> simp
        exact hlo_ge.trans ha.1.le
      have hb_le : b ≤ b₀ := by
        have hhi_le : hi_r ≤ b₀ := by dsimp [hi_r]; split_ifs <;> simp
        exact hb.2.le.trans hhi_le
      refine ⟨a, b, hT.Icc_subset ha₀T (hfD i).1 ⟨ha_ge, ha.2.le⟩,
        hT.Icc_subset (hfD i).1 hb₀T ⟨hb.1.le, hb_le⟩, ha.2, hb.1, by omega, ?_, ?_⟩
      · intro hi0
        have hlo_ge : (f ⟨i.1 - 1, by omega⟩ + f i) / 2 ≤ lo := by
          dsimp [lo]; simp only [hi0, ↓reduceDIte]; exact le_max_right _ _
        exact hlo_ge.trans_lt ha.1
      · intro hi1
        have hhi_le : hi_r ≤ (f i + f ⟨i.1 + 1, hi1⟩) / 2 := by
          dsimp [hi_r]; simp only [hi1, ↓reduceDIte]; exact min_le_right _ _
        exact hb.2.trans_le hhi_le
    choose a b haT hbT haf hfb hrank_lt hmid_l hmid_r using hstep
    have hchain_lt : ∀ m : ℕ, (hm : m < n) →
        (Q (b ⟨m + 1, by omega⟩)).rank < (Q (b ⟨m, by omega⟩)).rank := by
      intro m hm
      have h1 : b ⟨m, by omega⟩ < (f ⟨m, by omega⟩ + f ⟨m + 1, by omega⟩) / 2 :=
        hmid_r ⟨m, by omega⟩ (by dsimp; omega)
      have h2 : (f ⟨m, by omega⟩ + f ⟨m + 1, by omega⟩) / 2 < a ⟨m + 1, by omega⟩ := by
        simpa using hmid_l ⟨m + 1, by omega⟩ (by dsimp; omega)
      have hba : b ⟨m, by omega⟩ < a ⟨m + 1, by omega⟩ := h1.trans h2
      have hle : (Q (a ⟨m + 1, by omega⟩)).rank ≤ (Q (b ⟨m, by omega⟩)).rank :=
        hanti (hbT ⟨m, by omega⟩) (haT ⟨m + 1, by omega⟩) hba.le
      exact (hrank_lt ⟨m + 1, by omega⟩).trans_le hle
    have hbound : ∀ k : ℕ, (hk : k ≤ n) →
        (Q (b ⟨k, by omega⟩)).rank + k ≤ (Q (b ⟨0, by omega⟩)).rank := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        have h1 := ihm (by omega)
        have h2 := hchain_lt m (by omega)
        omega
    have hn := hbound n le_rfl
    have h0 := hrank_lt ⟨0, by omega⟩
    have hle_n := Matrix.rank_le_height (Q (a ⟨0, by omega⟩))
    omega
  refine ⟨hD_fin.toFinset, fun t ht => (hD_fin.mem_toFinset.mp ht).1, ?_⟩
  intro I hI_ord hI_sub s hs t ht
  refine eq_of_locally_const_ordConnected (f := fun x => (Q x).rank) hI_ord (fun x hx => ?_) hs ht
  have hx_notD : x ∉ D := fun hxD => (hI_sub hx).2 (hD_fin.mem_toFinset.mpr hxD)
  by_contra hnot
  exact hx_notD ⟨(hI_sub hx).1, hnot⟩

/-- Corollary 5.2 (`cor:NSD_dec`): Explicit piecewise-constant null-space basis decomposition
for a weakly decreasing positive semidefinite matrix function `Q` on an open interval `T`. -/
theorem nullspaceDec_explicit_basis {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_psd : ∀ t ∈ T, (Q t).PosSemidef) (hQ_dec : IsWeaklyDecreasing T Q) :
    ∃ (K : ℕ) (_ : 1 ≤ K) (τ : Fin (K + 2) → ℝ)
      (v : Module.Basis (Fin n) ℂ (Fin n → ℂ))
      (j₀ : ℕ) (j_minus j j_plus : Fin K → ℕ),
      StrictMono τ ∧
      (∀ i, τ i ∈ T) ∧
      (j₀ ≤ j_minus ⟨0, by omega⟩) ∧
      (∀ k : Fin K, j_minus k ≤ j k ∧ j k ≤ j_plus k ∧ j_plus k ≤ n) ∧
      (∀ k : Fin K, (hk : k.1 + 1 < K) → j_plus k ≤ j_minus ⟨k.1 + 1, hk⟩) ∧
      (∀ k : Fin K, LinearMap.ker (Q (τ ⟨k.1 + 1, by omega⟩)).mulVecLin =
        Submodule.span ℂ (v '' {i : Fin n | i.1 < j k})) ∧
      (∀ k : Fin K, ∀ Q_m Q_p : Matrix (Fin n) (Fin n) ℂ,
        Tendsto Q (𝓝[<] τ ⟨k.1 + 1, by omega⟩) (𝓝 Q_m) →
        Tendsto Q (𝓝[>] τ ⟨k.1 + 1, by omega⟩) (𝓝 Q_p) →
        LinearMap.ker Q_m.mulVecLin =
          Submodule.span ℂ (v '' {i : Fin n | i.1 < j_minus k}) ∧
        LinearMap.ker Q_p.mulVecLin =
          Submodule.span ℂ (v '' {i : Fin n | i.1 < j_plus k})) ∧
      (∀ t ∈ T, t < τ ⟨1, by omega⟩ →
        LinearMap.ker (Q t).mulVecLin = Submodule.span ℂ (v '' {i : Fin n | i.1 < j₀})) ∧
      (∀ k : Fin K, ∀ Q_p : Matrix (Fin n) (Fin n) ℂ,
        Tendsto Q (𝓝[>] τ ⟨k.1 + 1, by omega⟩) (𝓝 Q_p) →
        ∀ t ∈ Ioo (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩),
          LinearMap.ker (Q t).mulVecLin = LinearMap.ker Q_p.mulVecLin) ∧
      (∀ t ∈ T, τ ⟨K, by omega⟩ < t →
        LinearMap.ker (Q t).mulVecLin =
          Submodule.span ℂ (v '' {i : Fin n | i.1 < j ⟨K - 1, by omega⟩})) := by
  obtain ⟨S, hST, hS_const⟩ := nullspaceDec_finite_rankDrops hT hQ_psd hQ_dec
  have hQ_auc : IsMatrixAUCLoc T Q :=
    ((weaklyDecreasing_iff_auc_and_deriv_nonpos hT
      (fun t ht => (hQ_psd t ht).isHermitian)).mp hQ_dec).1
  have hp_hi : ∃ p_hi ∈ T, ∀ x ∈ S, x < p_hi := by
    by_cases hSne : S.Nonempty
    · obtain ⟨p, hpT, hlt⟩ := hT.exists_gt_mem (hST (S.max'_mem hSne))
      exact ⟨p, hpT, fun x hx => (S.le_max' x hx).trans_lt hlt⟩
    · obtain ⟨p, hpT⟩ := hT.nonempty
      exact ⟨p, hpT, fun x hx => absurd ⟨x, hx⟩ hSne⟩
  obtain ⟨p_hi, hp_hiT, hp_hi_gt⟩ := hp_hi
  let S' : Finset ℝ := insert p_hi S
  have hS'_ne : S'.Nonempty := Finset.insert_nonempty _ _
  have hS'T : (S' : Set ℝ) ⊆ T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact hp_hiT
    · exact hST hxS
  let K : ℕ := S'.card
  have hK : 1 ≤ K := Finset.one_le_card.mpr hS'_ne
  let emb : Fin K ↪o ℝ := S'.orderEmbOfFin rfl
  obtain ⟨p_lo, hp_loT, hp_lo_lt⟩ := hT.exists_lt_mem (hS'T (S'.min'_mem hS'_ne))
  obtain ⟨p_top, hp_topT, hp_top_gt⟩ := hT.exists_gt_mem (hS'T (S'.max'_mem hS'_ne))
  let τ : Fin (K + 2) → ℝ := fun i =>
    if h0 : i.1 = 0 then p_lo
    else if h1 : i.1 ≤ K then emb ⟨i.1 - 1, by omega⟩
    else p_top
  have hemb_min : emb ⟨0, by omega⟩ = S'.min' hS'_ne := by
    apply le_antisymm
    · have hmem : S'.min' hS'_ne ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]; exact S'.min'_mem hS'_ne
      obtain ⟨j, hj⟩ := hmem
      rw [← hj]
      exact emb.monotone (show (⟨0, by omega⟩ : Fin K) ≤ j from Nat.zero_le j.1)
    · exact S'.min'_le _ (by simp [emb])
  have hS'_max : S'.max' hS'_ne = p_hi := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun x hx => ?_
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact le_rfl
      · exact (hp_hi_gt x hxS).le
    · exact S'.le_max' _ (Finset.mem_insert_self _ _)
  have hemb_max : emb ⟨K - 1, by omega⟩ = p_hi := by
    have heq : emb ⟨K - 1, by omega⟩ = S'.max' hS'_ne := by
      apply le_antisymm
      · exact S'.le_max' _ (by simp [emb])
      · have hmem : S'.max' hS'_ne ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]; exact S'.max'_mem hS'_ne
        obtain ⟨j, hj⟩ := hmem
        rw [← hj]
        exact emb.monotone (show j ≤ ⟨K - 1, by omega⟩ by change j.1 ≤ K - 1; omega)
    exact heq.trans hS'_max
  have hτ_mono : StrictMono τ := by
    intro a b hab
    have hval : a.1 < b.1 := hab
    dsimp [τ]
    split_ifs with ha0 ha1 hb0 hb1 hb0' hb1'
    · omega
    · exact hp_lo_lt.trans_le (hemb_min ▸ emb.monotone (show (⟨0, by omega⟩ : Fin K) ≤ _ from
        Nat.zero_le _))
    · exact hp_lo_lt.trans ((S'.min'_le _ (S'.max'_mem hS'_ne)).trans_lt hp_top_gt)
    · omega
    · exact emb.strictMono (show (⟨a.1 - 1, by omega⟩ : Fin K) < ⟨b.1 - 1, by omega⟩ by
        change a.1 - 1 < b.1 - 1; omega)
    · exact (S'.le_max' _ (by simp [emb])).trans_lt hp_top_gt
    · omega
    · omega
    · omega
  have hτT : ∀ i, τ i ∈ T := by
    intro i; dsimp [τ]; split_ifs
    · exact hp_loT
    · exact hS'T (by simp [emb])
    · exact hp_topT
  let 𝒞 : Set (Submodule ℂ (Fin n → ℂ)) :=
    {W | ∃ t ∈ T, W = LinearMap.ker (Q t).mulVecLin ∨
      (∃ M, Tendsto Q (𝓝[<] t) (𝓝 M) ∧ W = LinearMap.ker M.mulVecLin) ∨
      (∃ M, Tendsto Q (𝓝[>] t) (𝓝 M) ∧ W = LinearMap.ker M.mulVecLin)}
  obtain ⟨v, hv⟩ :=
    exists_basis_of_submodule_chain 𝒞 (nullspaceDec_ker_family_chain hT hQ_psd hQ_dec)
  have hlim_ex : ∀ k : Fin K, ∃ Q_m Q_p,
      Tendsto Q (𝓝[<] τ ⟨k.1 + 1, by omega⟩) (𝓝 Q_m) ∧
      Tendsto Q (𝓝[>] τ ⟨k.1 + 1, by omega⟩) (𝓝 Q_p) :=
    fun k => auc_exists_leftLim_rightLim hT hQ_auc (hτT ⟨k.1 + 1, by omega⟩)
  choose Qm Qp hQm hQp using hlim_ex
  let j₀ : ℕ := Module.finrank ℂ (LinearMap.ker (Q (τ ⟨0, by omega⟩)).mulVecLin)
  let j_minus : Fin K → ℕ := fun k => Module.finrank ℂ (LinearMap.ker (Qm k).mulVecLin)
  let j : Fin K → ℕ :=
    fun k => Module.finrank ℂ (LinearMap.ker (Q (τ ⟨k.1 + 1, by omega⟩)).mulVecLin)
  let j_plus : Fin K → ℕ := fun k => Module.finrank ℂ (LinearMap.ker (Qp k).mulVecLin)
  have hker_const : ∀ I : Set ℝ, I.OrdConnected → I ⊆ T \ (S : Set ℝ) →
      ∀ s ∈ I, ∀ t ∈ I, LinearMap.ker (Q s).mulVecLin = LinearMap.ker (Q t).mulVecLin := by
    intro I hI hIT s hs t ht
    have haux : ∀ a ∈ I, ∀ c ∈ I, a ≤ c →
        LinearMap.ker (Q a).mulVecLin = LinearMap.ker (Q c).mulVecLin := by
      intro a ha c hc hac
      have hle : LinearMap.ker (Q a).mulVecLin ≤ LinearMap.ker (Q c).mulVecLin :=
        ker_le_ker_of_posSemidef_le (hQ_psd c (hIT hc).1) (hQ_psd a (hIT ha).1)
          ((isWeaklyDecreasing_iff.mp hQ_dec).2 (hIT ha).1 (hIT hc).1 hac)
      have hrk := hS_const I hI hIT a ha c hc
      have h1 := rank_add_finrank_ker (Q a)
      have h2 := rank_add_finrank_ker (Q c)
      exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
    rcases le_total s t with h | h
    · exact haux s hs t ht h
    · exact (haux t ht s hs h).symm
  refine ⟨K, hK, τ, v, j₀, j_minus, j, j_plus, hτ_mono, hτT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hk := nullspaceDec_ker_chain hT hQ_psd hQ_dec (hτT ⟨0, by omega⟩) (hτT ⟨1, by omega⟩)
      (hτT ⟨2, by omega⟩)
      (hτ_mono (show (⟨0, by omega⟩ : Fin (K + 2)) < ⟨1, by omega⟩ from Nat.zero_lt_one))
      (hτ_mono (show (⟨1, by omega⟩ : Fin (K + 2)) < ⟨2, by omega⟩ from Nat.lt_succ_self 1))
      (hQm ⟨0, by omega⟩) (hQp ⟨0, by omega⟩)
    exact Submodule.finrank_mono hk.1
  · intro k
    have hk := nullspaceDec_ker_chain hT hQ_psd hQ_dec
      (hτT ⟨k.1, by omega⟩) (hτT ⟨k.1 + 1, by omega⟩) (hτT ⟨k.1 + 2, by omega⟩)
      (hτ_mono (show (⟨k.1, by omega⟩ : Fin (K + 2)) < ⟨k.1 + 1, by omega⟩ by
        change k.1 < k.1 + 1; omega))
      (hτ_mono (show (⟨k.1 + 1, by omega⟩ : Fin (K + 2)) < ⟨k.1 + 2, by omega⟩ by
        change k.1 + 1 < k.1 + 2; omega))
      (hQm k) (hQp k)
    refine ⟨Submodule.finrank_mono hk.2.1, Submodule.finrank_mono hk.2.2.1, ?_⟩
    have hrk := rank_add_finrank_ker (Qp k)
    change Module.finrank ℂ (LinearMap.ker (Qp k).mulVecLin) ≤ n
    omega
  · intro k hk
    let mid : ℝ := (τ ⟨k.1 + 1, by omega⟩ + τ ⟨k.1 + 2, by omega⟩) / 2
    have hlt1 : τ ⟨k.1 + 1, by omega⟩ < mid := by
      have := hτ_mono (show (⟨k.1 + 1, by omega⟩ : Fin (K + 2)) < ⟨k.1 + 2, by omega⟩ by
        change k.1 + 1 < k.1 + 2; omega)
      dsimp [mid]; linarith
    have hlt2 : mid < τ ⟨k.1 + 2, by omega⟩ := by
      have := hτ_mono (show (⟨k.1 + 1, by omega⟩ : Fin (K + 2)) < ⟨k.1 + 2, by omega⟩ by
        change k.1 + 1 < k.1 + 2; omega)
      dsimp [mid]; linarith
    have hmidT : mid ∈ T :=
      hT.Icc_subset (hτT ⟨k.1 + 1, by omega⟩) (hτT ⟨k.1 + 2, by omega⟩) ⟨hlt1.le, hlt2.le⟩
    have h1 := (nullspaceDec_ker_chain hT hQ_psd hQ_dec
      (hτT ⟨k.1, by omega⟩) (hτT ⟨k.1 + 1, by omega⟩) hmidT
      (hτ_mono (show (⟨k.1, by omega⟩ : Fin (K + 2)) < ⟨k.1 + 1, by omega⟩ by
        change k.1 < k.1 + 1; omega)) hlt1 (hQm k) (hQp k)).2.2.2
    have h2 := (nullspaceDec_ker_chain hT hQ_psd hQ_dec
      hmidT (hτT ⟨k.1 + 2, by omega⟩) (hτT ⟨k.1 + 3, by omega⟩)
      hlt2 (hτ_mono (show (⟨k.1 + 2, by omega⟩ : Fin (K + 2)) < ⟨k.1 + 3, by omega⟩ by
        change k.1 + 2 < k.1 + 3; omega))
      (hQm ⟨k.1 + 1, hk⟩) (hQp ⟨k.1 + 1, hk⟩)).1
    exact Submodule.finrank_mono (h1.trans h2)
  · intro k
    exact hv _ ⟨τ ⟨k.1 + 1, by omega⟩, hτT _, Or.inl rfl⟩
  · intro k Q_m Q_p hm hp
    rw [tendsto_nhds_unique hm (hQm k), tendsto_nhds_unique hp (hQp k)]
    exact ⟨hv _ ⟨τ ⟨k.1 + 1, by omega⟩, hτT _, Or.inr (Or.inl ⟨Qm k, hQm k, rfl⟩)⟩,
      hv _ ⟨τ ⟨k.1 + 1, by omega⟩, hτT _, Or.inr (Or.inr ⟨Qp k, hQp k, rfl⟩)⟩⟩
  · intro t ht hlt
    have hI_ord : (T ∩ Iio (τ ⟨1, by omega⟩)).OrdConnected :=
      hT.ordConnected.inter ordConnected_Iio
    have hI_sub : T ∩ Iio (τ ⟨1, by omega⟩) ⊆ T \ (S : Set ℝ) := by
      rintro x ⟨hxT, hxlt⟩
      refine ⟨hxT, fun hxS => ?_⟩
      have hxS' : x ∈ S' := Finset.mem_insert_of_mem hxS
      have hmin : τ ⟨1, by omega⟩ ≤ x := by
        have h1 : τ ⟨1, by omega⟩ = S'.min' hS'_ne := by simp [τ, hK, hemb_min]
        rw [h1]; exact S'.min'_le x hxS'
      exact not_lt.mpr hmin hxlt
    have h0_mem : τ ⟨0, by omega⟩ ∈ T ∩ Iio (τ ⟨1, by omega⟩) :=
      ⟨hτT _, hτ_mono (show (⟨0, by omega⟩ : Fin (K + 2)) < ⟨1, by omega⟩ from Nat.zero_lt_one)⟩
    rw [hker_const _ hI_ord hI_sub t ⟨ht, hlt⟩ _ h0_mem]
    exact hv _ ⟨τ ⟨0, by omega⟩, hτT _, Or.inl rfl⟩
  · intro k Q_p hp t ht
    have hI_sub : Ioo (τ ⟨k.1 + 1, by omega⟩) (τ ⟨k.1 + 2, by omega⟩) ⊆ T \ (S : Set ℝ) := by
      intro x hx
      refine ⟨hT.Icc_subset (hτT _) (hτT _) ⟨hx.1.le, hx.2.le⟩, fun hxS => ?_⟩
      have hxS' : x ∈ S' := Finset.mem_insert_of_mem hxS
      have hmem : x ∈ Set.range emb := by simp [emb, hxS']
      obtain ⟨m, rfl⟩ := hmem
      have hτk : τ ⟨k.1 + 1, by omega⟩ = emb k := by
        have h2 : k.1 + 1 ≤ K := by omega
        simp [τ, h2]
      have hkm : k < m := emb.strictMono.lt_iff_lt.mp (hτk ▸ hx.1)
      by_cases hlast : k.1 + 1 < K
      · have hτk2 : τ ⟨k.1 + 2, by omega⟩ = emb ⟨k.1 + 1, hlast⟩ := by
          have h2 : k.1 + 2 ≤ K := by omega
          simp [τ, h2]
        have hmk : m < ⟨k.1 + 1, hlast⟩ := emb.strictMono.lt_iff_lt.mp (hτk2 ▸ hx.2)
        have : k.1 < m.1 := hkm
        have : m.1 < k.1 + 1 := hmk
        omega
      · have hk_eq : k.1 = K - 1 := by omega
        have : k.1 < m.1 := hkm
        omega
    have hev := nullspaceDec_ker_eventually_right hT hQ_psd hQ_dec (hτT ⟨k.1 + 1, by omega⟩) hp
    have hlt_tau : τ ⟨k.1 + 1, by omega⟩ < τ ⟨k.1 + 2, by omega⟩ :=
      hτ_mono (show (⟨k.1 + 1, by omega⟩ : Fin (K + 2)) < ⟨k.1 + 2, by omega⟩ by
        change k.1 + 1 < k.1 + 2; omega)
    obtain ⟨s, hs_ker, hs_mem⟩ := (hev.and (Ioo_mem_nhdsGT hlt_tau)).exists
    rw [hker_const _ ordConnected_Ioo hI_sub t ht s hs_mem, hs_ker]
  · intro t ht hgt
    have hτK : τ ⟨K, by omega⟩ = p_hi := by
      have h1 : K ≠ 0 := by omega
      simp [τ, h1, hemb_max]
    have hI_ord : (T ∩ Ici p_hi).OrdConnected := hT.ordConnected.inter ordConnected_Ici
    have hI_sub : T ∩ Ici p_hi ⊆ T \ (S : Set ℝ) := by
      rintro x ⟨hxT, hxge⟩
      exact ⟨hxT, fun hxS => not_lt.mpr hxge (hp_hi_gt x hxS)⟩
    rw [hker_const _ hI_ord hI_sub t ⟨ht, hτK ▸ hgt.le⟩ p_hi ⟨hp_hiT, le_rfl⟩, ← hτK]
    have hK_val : K - 1 + 1 = K := by omega
    have hK_idx : (⟨K - 1 + 1, by omega⟩ : Fin (K + 2)) = ⟨K, by omega⟩ := Fin.ext hK_val
    have hspec := hv _ ⟨τ ⟨K, by omega⟩, hτT _, Or.inl rfl⟩
    dsimp only [j]
    rw [hK_idx]
    exact hspec

/-! ### Remark 5.3 (`rem:rank`) -/

/-- Remark 5.3 (`rem:rank`): On any compact subinterval `[t₀, t₁]` where `Qt` has constant-rank
null-space block form of rank `r`, the leading `r × r` subblock `Qt₁₁` is positive definite and
lies in `AUC([t₀, t₁], H_r)`. -/
theorem nullspaceDec_subblock_auc {n r : ℕ} {hr : r ≤ n} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {Qt : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ : IsMatrixAUC t₀ t₁ Qt)
    (hblk : ∀ t ∈ Icc t₀ t₁, HasNullSpaceBlockForm (Qt t) r hr) :
    IsMatrixAUC t₀ t₁ (fun t => (Qt t).submatrix (Fin.castLE hr) (Fin.castLE hr)) ∧
      ∀ t ∈ Icc t₀ t₁, ((Qt t).submatrix (Fin.castLE hr) (Fin.castLE hr)).PosDef := by
  let P : Matrix (Fin n) (Fin r) ℂ :=
    Matrix.of (fun i j => if i = Fin.castLE hr j then (1 : ℂ) else 0)
  have hP_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ => P) t₀ t₁ :=
    (LipschitzWith.const P).lipschitzOnWith.absolutelyContinuousOnInterval
  have hcong := auc_congruence ht hQ hP_ac
  have hsub_eq : (fun t => Pᴴ * Qt t * P) =
      (fun t => (Qt t).submatrix (Fin.castLE hr) (Fin.castLE hr)) := by
    ext t a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, P,
      Matrix.of_apply]
    simp [Finset.sum_ite_eq']
  rw [hsub_eq] at hcong
  exact ⟨hcong, fun t ht => (hasNullSpaceBlockForm_iff.mp (hblk t ht)).1⟩

end Papers.arxiv_2412_16347
