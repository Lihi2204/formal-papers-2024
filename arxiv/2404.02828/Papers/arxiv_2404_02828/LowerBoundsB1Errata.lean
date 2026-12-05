module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel de Bondt, "A camel with a less
   strict diet", arXiv:2404.02828 (v1), https://arxiv.org/abs/2404.02828v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02828.LowerBoundsB1

/-!
# Fractional Counterexample to Theorem 3.3 (`arXiv:2404.02828v1`, Section 3)

This module proves that the round-trip claim of Theorem 3.3 for $B = 1$ fails for fractional
$N > 6$, via the explicit counterexample $N = 13/2$ (`theorem_3_3_fractional_counterexample`).
-/

public section

namespace Papers.arxiv_2404_02828

/-! ### Counterexample to Theorem 3.3 for fractional $N = 13/2$ -/

private lemma initialState_thirteen_halves_pos :
    (initialState (13 / 2 : ℝ)).pos = 0 := rfl

private lemma initialState_thirteen_halves_floor :
    ⌊(13 / 2 : ℝ)⌋₊ = 6 := by
  rw [Nat.floor_eq_iff (by norm_num)]
  constructor <;> norm_num

private lemma initialState_thirteen_halves_stomach :
    (initialState (13 / 2 : ℝ)).stomach = 1 / 2 := by
  rw [initialState_stomach, initialState_thirteen_halves_floor]
  norm_num

private lemma initialState_thirteen_halves_stocks :
    (initialState (13 / 2 : ℝ)).stocks = Finsupp.single 0 6 := by
  rw [initialState_stocks, initialState_thirteen_halves_floor]

private lemma invPotential_thirteen_halves :
    invPotential 1 (13 / 2 : ℝ) + 1 / 2 = 25 / 12 := by
  have hbase : 1 + 2 / (1 : ℝ) = 3 := by norm_num
  have hc := invPotential_linear_cell (B := 1) (y := 13 / 2) zero_lt_one 1
    (by rw [hbase]; norm_num) (by rw [hbase]; norm_num)
  rw [hbase] at hc
  simp only [Nat.cast_one, pow_one] at hc
  linarith

private lemma potential_one_value (x : ℝ) :
    (0 ≤ x → x ≤ 1 → potential 1 x = 1 + 2 * x) ∧
    (1 ≤ x → x ≤ 2 → potential 1 x = 3 * (1 + 2 * (x - 1))) := by
  refine ⟨fun hx0 hx1 ↦ ?_, fun hx1 hx2 ↦ ?_⟩
  · have h := potential_of_mem_Icc (B := 1) one_pos (k := 0)
      (by simpa using hx0) (by simpa using hx1)
    norm_num at h ⊢; exact h
  · have h := potential_of_mem_Icc (B := 1) one_pos (k := 1) (by simpa using hx1)
      (by norm_num; exact hx2)
    norm_num at h ⊢; exact h

private lemma sz_level_bound_le_two {sz s : CamelState} (hv_sz : sz.Valid 1)
    (hs_pos : s.pos = 0) (t_zs : CamelTrace 1 sz s) (hsz1 : sz.stomach = 1)
    (hsz_gt1 : 1 < sz.pos) (_hsz_le2 : sz.pos ≤ 2) :
    ((1 : ℝ) / 2) * potential 1 sz.pos ≤
      (sz.allBananas.sum fun x k ↦ (k : ℝ) * potential 1 (min x (sz.pos - 1))) +
        ((1 : ℝ) / 2) * potential 1 (sz.pos - 1) := by
  have hilt : ((1 : ℕ) : ℝ) + max 0 (sz.stomach - 1) < sz.pos := by
    rw [hsz1, sub_self, max_self, add_zero, Nat.cast_one]
    exact hsz_gt1
  have hc := countGe_bound_of_reach_zero hs_pos 1 t_zs hv_sz (by linarith) hilt
  rw [hsz1, sub_self, max_self, sub_zero, Nat.cast_one] at hc
  have hcR : (1 : ℝ) ≤ sz.allBananas.sum fun x k ↦ if sz.pos - 1 ≤ x then (k : ℝ) else 0 := by
    have h1 : (1 : ℝ) ≤ (countGe (sz.pos - 1) sz.allBananas : ℝ) := by exact_mod_cast hc
    simpa [countGe_def] using h1
  have hpot_diff : potential 1 sz.pos - potential 1 (sz.pos - 1) =
      2 * potential 1 (sz.pos - 1) := by
    have hadd := potential_add_one one_pos (sz.pos - 1)
    simp only [sub_add_cancel] at hadd
    linarith
  have hmono : ∀ x, (if sz.pos - 1 ≤ x then potential 1 (sz.pos - 1) else 0) ≤
      potential 1 (min x (sz.pos - 1)) := by
    intro x; split_ifs with hx
    · rw [min_eq_right hx]
    · exact potential_nonneg one_pos _
  have hsum_le : potential 1 (sz.pos - 1) ≤
      sz.allBananas.sum fun x k ↦ (k : ℝ) * potential 1 (min x (sz.pos - 1)) := by
    calc potential 1 (sz.pos - 1)
        = potential 1 (sz.pos - 1) * 1 := (mul_one _).symm
      _ ≤ potential 1 (sz.pos - 1) *
            (sz.allBananas.sum fun x k ↦ if sz.pos - 1 ≤ x then (k : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left hcR (potential_nonneg one_pos _)
      _ = sz.allBananas.sum fun x k ↦
            (k : ℝ) * (if sz.pos - 1 ≤ x then potential 1 (sz.pos - 1) else 0) := by
          simp only [Finsupp.sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ ↦ ?_)
          split_ifs <;> ring
      _ ≤ sz.allBananas.sum fun x k ↦ (k : ℝ) * potential 1 (min x (sz.pos - 1)) :=
          Finsupp.sum_le_sum (fun x _ ↦ mul_le_mul_of_nonneg_left (hmono x) (Nat.cast_nonneg _))
  linarith [hpot_diff, hsum_le]

private lemma u_sz_forced {u z : ℝ} (hu0 : 0 ≤ u) (hz1 : 1 < z) (hmid : 19 / 12 ≤ (u + z) / 2)
    (hle_sum : 1 / 2 * potential 1 u + 1 / 2 * potential 1 z ≤ 13 / 2)
    (hz_le2_bound : z ≤ 2 → 1 / 2 * potential 1 u + 1 / 2 * potential 1 z ≤
      5 + 1 / 2 * potential 1 (z - 1)) :
    z = 2 ∧ u = 7 / 6 := by
  have hp1 : potential 1 (1 : ℝ) = 3 := by rw [potential_one]; norm_num
  have hp2 : potential 1 (2 : ℝ) = 9 :=
    (potential_one_value 2).2 (by norm_num) le_rfl |>.trans (by norm_num)
  have hp3 : potential 1 (3 : ℝ) = 27 := by
    have h := potential_add_one one_pos 2; rw [hp2] at h; norm_num at h ⊢; linarith
  have h19 : potential 1 (19 / 12 : ℝ) = 13 / 2 :=
    ((potential_one_value (19 / 12 : ℝ)).2 (by norm_num) (by norm_num)).trans (by norm_num)
  have hjen := potential_jensen_two one_pos u z
  have hmono := potential_mono one_pos hmid
  have hpot_eq : 1 / 2 * potential 1 u + 1 / 2 * potential 1 z = 13 / 2 := by linarith
  have hz_le2 : z ≤ 2 := by
    by_contra hz_gt2; push Not at hz_gt2
    have hpot_z_gt9 : 9 < potential 1 z := by linarith [potential_strictMono one_pos hz_gt2, hp2]
    have hz_le3 : z ≤ 3 := by
      have hp_z_lt13 : potential 1 z < 13 := by linarith [potential_pos one_pos u]
      by_contra h3; push Not at h3
      have hm3 : potential 1 (3 : ℝ) ≤ potential 1 z := potential_mono one_pos (le_of_lt h3)
      linarith [hm3, hp3, hp_z_lt13]
    have hpot_z : potential 1 z = 9 + 18 * (z - 2) := by
      have hadd := potential_add_one one_pos (z - 1)
      simp only [sub_add_cancel] at hadd
      have hlin := (potential_one_value (z - 1)).2 (by linarith) (by linarith)
      rw [hadd, hlin]; ring
    have hu_lt2 : u < 2 := by
      by_contra hu2; push Not at hu2
      linarith [potential_mono one_pos hu2, hp2]
    by_cases hu1 : 1 ≤ u
    · have hpu := (potential_one_value u).2 hu1 (le_of_lt hu_lt2)
      linarith
    · push Not at hu1
      have hpu := (potential_one_value u).1 hu0 (le_of_lt hu1)
      linarith
  have hz_eq2 : z = 2 := by
    by_contra hne
    have hz_lt2 : z < 2 := lt_of_le_of_ne hz_le2 hne
    have hsum_bd := hz_le2_bound hz_le2
    have hpot_z : potential 1 z = 3 * (1 + 2 * (z - 1)) :=
      (potential_one_value z).2 (le_of_lt hz1) (le_of_lt hz_lt2)
    have hpot_m : potential 1 (z - 1) = 1 + 2 * (z - 1) :=
      (potential_one_value (z - 1)).1 (by linarith) (by linarith)
    have hpot_z_lt9 : potential 1 z < 9 := by linarith [potential_strictMono one_pos hz_lt2, hp2]
    have hu_gt1 : 1 < u := by
      by_contra hu1; push Not at hu1
      linarith [potential_mono one_pos hu1, hp1]
    have hu_le2 : u ≤ 2 := by
      by_contra hu2; push Not at hu2
      linarith [potential_mono one_pos (le_of_lt hu2), hp2, potential_nonneg one_pos z]
    have hpot_u : potential 1 u = 3 * (1 + 2 * (u - 1)) :=
      (potential_one_value u).2 (le_of_lt hu_gt1) hu_le2
    linarith
  have hu_ge1 : 1 ≤ u := by linarith
  have hu_le2 : u ≤ 2 := by
    by_contra hu2; push Not at hu2
    have hm2 : potential 1 2 ≤ potential 1 u := potential_mono one_pos (le_of_lt hu2)
    rw [hz_eq2, hp2] at hpot_eq
    linarith
  have hpot_u : potential 1 u = 3 * (1 + 2 * (u - 1)) := (potential_one_value u).2 hu_ge1 hu_le2
  have hu_eq : u = 7 / 6 := by rw [hz_eq2, hp2] at hpot_eq; linarith
  exact ⟨hz_eq2, hu_eq⟩

private lemma finsupp_single_one_of_sum_three (f : ℝ →₀ ℕ) (hf1 : 1 ≤ f 1)
    (hf_nonneg : ∀ z ∈ f.support, 0 ≤ z)
    (hf_sum : f.sum (fun z k ↦ (k : ℝ) * potential 1 z) = 3) :
    f = Finsupp.single 1 1 := by
  have hp1 : potential 1 (1 : ℝ) = 3 := by rw [potential_one]; norm_num
  have hf_1_eq : f 1 = 1 := by
    by_contra hne
    have hf2 : 2 ≤ f 1 := by omega
    have h1mem : (1 : ℝ) ∈ f.support := Finsupp.mem_support_iff.mpr (by omega)
    have hle : (f 1 : ℝ) * potential 1 1 ≤ f.sum (fun z k ↦ (k : ℝ) * potential 1 z) := by
      rw [Finsupp.sum]
      exact Finset.single_le_sum (f := fun z ↦ (f z : ℝ) * potential 1 z)
        (fun z _ ↦ mul_nonneg (Nat.cast_nonneg _) (potential_nonneg one_pos z)) h1mem
    have h6 : (6 : ℝ) ≤ (f 1 : ℝ) * potential 1 1 := by
      rw [hp1]; exact_mod_cast (by omega : 6 ≤ f 1 * 3)
    linarith
  ext z
  by_cases hz : z = 1
  · subst hz; simp [hf_1_eq]
  · have hz0 : f z = 0 := by
      by_contra hnz
      have hzmem : z ∈ f.support := Finsupp.mem_support_iff.mpr hnz
      have h1mem : (1 : ℝ) ∈ f.support := Finsupp.mem_support_iff.mpr (by omega)
      have hpair : ({1, z} : Finset ℝ) ⊆ f.support := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have hp1w : (f 1 : ℝ) * potential 1 1 = 3 := by rw [hf_1_eq, hp1]; ring
      have hpz : 1 ≤ (f z : ℝ) * potential 1 z := by
        have hfz1 : (1 : ℝ) ≤ (f z : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hnz
        have hp_ge1 : 1 ≤ potential 1 z := by
          have h0 : potential 1 (0 : ℝ) = 1 := potential_zero (1 : ℝ)
          linarith [potential_mono one_pos (hf_nonneg z hzmem), h0]
        nlinarith
      have hsum_pair : (f 1 : ℝ) * potential 1 1 + (f z : ℝ) * potential 1 z ≤
          f.sum (fun z k ↦ (k : ℝ) * potential 1 z) := by
        calc (f 1 : ℝ) * potential 1 1 + (f z : ℝ) * potential 1 z
            = ∑ w ∈ ({1, z} : Finset ℝ), ((f w : ℝ) * potential 1 w) :=
              (Finset.sum_pair (f := fun w ↦ (f w : ℝ) * potential 1 w) (Ne.symm hz)).symm
          _ ≤ ∑ w ∈ f.support, ((f w : ℝ) * potential 1 w) :=
              Finset.sum_le_sum_of_subset_of_nonneg hpair
                (fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (potential_nonneg one_pos _))
      linarith
    simp [hz, hz0]

private lemma mapDomain_sub_single_err {g : ℝ → ℝ} (f : ℝ →₀ ℕ) (x : ℝ) (k : ℕ) (hk : k ≤ f x) :
    k ≤ (f.mapDomain g) (g x) ∧
    (f - Finsupp.single x k).mapDomain g = f.mapDomain g - Finsupp.single (g x) k := by
  have hsplit : f = (f - Finsupp.single x k) + Finsupp.single x k := by
    ext y; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    by_cases hy : y = x <;> simp [hy, Nat.sub_add_cancel, hk]
  have hmap := congrArg (Finsupp.mapDomain g) hsplit
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single] at hmap
  refine ⟨?_, ?_⟩
  · have hgx := DFunLike.congr_fun hmap (g x)
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hgx; omega
  · ext y; have hy := DFunLike.congr_fun hmap y
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply] at hy ⊢; omega

private lemma abs_min_sub_min_le_err (a b u : ℝ) : |min a u - min b u| ≤ |a - b| := by
  rcases le_total a u with ha | ha <;> rcases le_total b u with hb | hb
  · rw [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; linarith
  · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _

private lemma maxPos_cast_end_err {B : ℕ} {a b c : CamelState} (h : b = c)
    (t : CamelTrace B a b) : (h ▸ t).maxPos = t.maxPos := by
  subst h; rfl

private lemma walkDist_cast_start_err {B : ℕ} {a b c : CamelState} (h : a = b)
    (t : CamelTrace B a c) : (h ▸ t).walkDist = t.walkDist := by
  subst h; rfl

private noncomputable def burnStomachHalf_err {B : ℕ} (u : ℝ) (hu : 1 ≤ u) (s : CamelState)
    (hpos0 : 0 ≤ s.pos) (hposu : s.pos ≤ u) {ε : ℝ} (hε0 : 0 ≤ ε) (hεs : ε ≤ s.stomach)
    (hε1 : ε ≤ 1) :
    Σ' tr : CamelTrace B s { s with stomach := s.stomach - ε }, tr.maxPos ≤ u :=
  let xm : ℝ := if s.pos ≤ u / 2 then s.pos + ε / 2 else s.pos - ε / 2
  have hxm_def : xm = if s.pos ≤ u / 2 then s.pos + ε / 2 else s.pos - ε / 2 := rfl
  have hxm0 : 0 ≤ xm := by rw [hxm_def]; split_ifs <;> linarith
  have hxmu : xm ≤ u := by rw [hxm_def]; split_ifs <;> linarith
  have habs_xm : |xm - s.pos| = ε / 2 := by
    rw [hxm_def]; split_ifs
    · rw [show s.pos + ε / 2 - s.pos = ε / 2 by ring, abs_of_nonneg (by linarith)]
    · rw [show s.pos - ε / 2 - s.pos = -(ε / 2) by ring, abs_neg, abs_of_nonneg (by linarith)]
  have hd1 : |xm - s.pos| ≤ s.stomach := by rw [habs_xm]; linarith
  let sm : CamelState := { s with pos := xm, stomach := s.stomach - |xm - s.pos| }
  have habs_sm : |s.pos - sm.pos| = ε / 2 := by
    change |s.pos - xm| = ε / 2; rw [abs_sub_comm, habs_xm]
  have hd2 : |s.pos - sm.pos| ≤ sm.stomach := by
    rw [habs_sm]; dsimp [sm]; rw [habs_xm]; linarith
  have hfin : { sm with pos := s.pos, stomach := sm.stomach - |s.pos - sm.pos| } =
      { s with stomach := s.stomach - ε } := by
    ext <;> simp [sm, habs_xm, habs_sm]; ring
  let tr : CamelTrace B s { s with stomach := s.stomach - ε } :=
    .cons (.walk s xm hxm0 hd1) (.cons (hfin ▸ .walk sm s.pos hpos0 hd2) (.nil _))
  ⟨tr, by
    rw [show tr.maxPos = max s.pos (max xm s.pos) from rfl]
    exact max_le hposu (max_le hxmu hposu)⟩

private noncomputable def burnStomachInBounds_err {B : ℕ} (u : ℝ) (hu : 1 ≤ u) (s : CamelState)
    (hpos0 : 0 ≤ s.pos) (hposu : s.pos ≤ u) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδs : δ ≤ s.stomach)
    (hδ2 : δ ≤ 2) :
    Σ' tr : CamelTrace B s { s with stomach := s.stomach - δ }, tr.maxPos ≤ u :=
  let s1 := { s with stomach := s.stomach - δ / 2 }
  let ⟨tr1, h1⟩ := burnStomachHalf_err u hu s hpos0 hposu (by linarith) (by linarith) (by linarith)
  let ⟨tr2, h2⟩ := burnStomachHalf_err u hu s1 hpos0 hposu (by linarith)
    (by dsimp [s1]; linarith) (by linarith)
  have hfin : { s1 with stomach := s1.stomach - δ / 2 } = { s with stomach := s.stomach - δ } := by
    ext <;> simp [s1]; ring
  ⟨tr1.append (hfin ▸ tr2), by
    rw [CamelTrace.maxPos_append, maxPos_cast_end_err hfin]
    exact max_le h1 h2⟩

private noncomputable def truncateTraceBounded_err {B : ℕ} {u : ℝ} (hu : 1 ≤ u)
    {s₁ s₂ : CamelState} (hv : s₁.Valid B) (t : CamelTrace B s₁ s₂) :
    Σ' tr : CamelTrace B (truncateState u s₁) (truncateState u s₂), tr.maxPos ≤ u :=
  match t with
  | .nil a => ⟨.nil (truncateState u a), by simp [truncateState_pos]⟩
  | .cons h tr => by
    have hv2 := h.valid hv
    let ⟨ih', hmax_ih⟩ := truncateTraceBounded_err hu hv2 tr
    cases h with
    | drop k hk =>
      have hfin :
          { truncateState u s₁ with
            back := (truncateState u s₁).back - k,
            stocks := (truncateState u s₁).stocks +
              Finsupp.single (truncateState u s₁).pos k } =
          truncateState u
            { s₁ with back := s₁.back - k, stocks := s₁.stocks + Finsupp.single s₁.pos k } := by
        ext <;> simp [truncateState_pos, truncateState_stomach, truncateState_back,
          truncateState_stocks, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      exact ⟨.cons (hfin ▸ .drop (truncateState u s₁) k hk) ih',
        by rw [CamelTrace.maxPos_cons]; exact max_le (by simp [truncateState_pos]) hmax_ih⟩
    | pickUp k hk hs =>
      let hpair := mapDomain_sub_single_err (g := fun v ↦ min v u) s₁.stocks s₁.pos k hs
      have hfin :
          { truncateState u s₁ with
            back := (truncateState u s₁).back + k,
            stocks := (truncateState u s₁).stocks -
              Finsupp.single (truncateState u s₁).pos k } =
          truncateState u
            { s₁ with back := s₁.back + k, stocks := s₁.stocks - Finsupp.single s₁.pos k } := by
        ext <;> simp [truncateState_pos, truncateState_stomach, truncateState_back,
          truncateState_stocks, hpair.2]
      exact ⟨.cons (hfin ▸ .pickUp (truncateState u s₁) k hk hpair.1) ih',
        by rw [CamelTrace.maxPos_cons]; exact max_le (by simp [truncateState_pos]) hmax_ih⟩
    | eatFromBack hst hb =>
      have hfin :
          { truncateState u s₁ with
            back := (truncateState u s₁).back - 1,
            stomach := (truncateState u s₁).stomach + 1 } =
          truncateState u { s₁ with back := s₁.back - 1, stomach := s₁.stomach + 1 } := by
        ext <;> simp [truncateState_pos, truncateState_stomach, truncateState_back,
          truncateState_stocks]
      exact ⟨.cons (hfin ▸ .eatFromBack (truncateState u s₁) hst hb) ih',
        by rw [CamelTrace.maxPos_cons]; exact max_le (by simp [truncateState_pos]) hmax_ih⟩
    | eatFromStock hst hs =>
      let hpair := mapDomain_sub_single_err (g := fun v ↦ min v u) s₁.stocks s₁.pos 1 hs
      have hfin :
          { truncateState u s₁ with
            stocks := (truncateState u s₁).stocks - Finsupp.single (truncateState u s₁).pos 1,
            stomach := (truncateState u s₁).stomach + 1 } =
          truncateState u (CamelState.mk s₁.pos (s₁.stomach + 1) s₁.back
            (s₁.stocks - Finsupp.single s₁.pos 1)) := by
        ext <;> simp [truncateState_pos, truncateState_stomach, truncateState_back,
          truncateState_stocks, hpair.2]
      exact ⟨.cons (hfin ▸ .eatFromStock (truncateState u s₁) hst hpair.1) ih',
        by rw [CamelTrace.maxPos_cons]; exact max_le (by simp [truncateState_pos]) hmax_ih⟩
    | walk x' hx' hd =>
      have hx'_min : 0 ≤ min x' u := le_min hx' (by linarith)
      have hd_min : |min x' u - (truncateState u s₁).pos| ≤ (truncateState u s₁).stomach :=
        le_trans (abs_min_sub_min_le_err x' s₁.pos u) hd
      let smid : CamelState :=
        { truncateState u s₁ with
          pos := min x' u,
          stomach := (truncateState u s₁).stomach - |min x' u - (truncateState u s₁).pos| }
      let δ : ℝ := |x' - s₁.pos| - |min x' u - min s₁.pos u|
      have hδ0 : 0 ≤ δ := sub_nonneg.mpr (abs_min_sub_min_le_err x' s₁.pos u)
      have hδs : δ ≤ smid.stomach := by
        dsimp [smid, truncateState_pos, truncateState_stomach, δ]; linarith
      have hδ2 : δ ≤ 2 := by
        have hst2 : s₁.stomach ≤ 2 := hv.2.2.1
        dsimp [δ]; linarith [abs_nonneg (min x' u - min s₁.pos u)]
      have hfin : { smid with stomach := smid.stomach - δ } =
          truncateState u { s₁ with pos := x', stomach := s₁.stomach - |x' - s₁.pos| } := by
        ext <;> simp [smid, truncateState_pos, truncateState_stomach, truncateState_back,
          truncateState_stocks, δ]
      let ⟨tb, htb⟩ :=
        burnStomachInBounds_err (B := B) u hu smid hx'_min (min_le_right _ _) hδ0 hδs hδ2
      exact ⟨.cons (.walk (truncateState u s₁) (min x' u) hx'_min hd_min)
          ((hfin ▸ tb).append ih'),
        by
          rw [CamelTrace.maxPos_cons, CamelTrace.maxPos_append, maxPos_cast_end_err hfin]
          exact max_le (by simp [truncateState_pos]) (max_le htb hmax_ih)⟩

private lemma finish_tr_u_err {sx : CamelState} (hv0 : (initialState (13 / 2 : ℝ)).Valid 1)
    (t_0x : CamelTrace 1 (initialState (13 / 2 : ℝ)) sx) {u : ℝ} (hu_eq : u = 7 / 6)
    (hsu_st : (truncateState u sx).stomach = 1)
    (hsu_tot : (truncateState u sx).totalBananas = 2) :
    ∃ tr_u : CamelTrace 1 (initialState (13 / 2 : ℝ)) (truncateState u sx),
      tr_u.walkDist = 7 / 2 ∧ tr_u.maxPos ≤ 7 / 6 := by
  have hu0 : 0 ≤ u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have htr_init : truncateState u (initialState (13 / 2 : ℝ)) = initialState (13 / 2 : ℝ) :=
    truncateState_initialState hu0
  rcases truncateTraceBounded_err hu1 hv0 t_0x with ⟨tr_bd, htr_bd_max⟩
  have htr_wd_bd : tr_bd.walkDist = 7 / 2 := by
    have hf := tr_bd.totalFuel_eq
    have htf_init : (truncateState u (initialState (13 / 2 : ℝ))).totalFuel = 13 / 2 :=
      (congrArg CamelState.totalFuel htr_init).trans (initialState_totalFuel _)
    rw [htf_init, CamelState.totalFuel_def, hsu_st, hsu_tot] at hf
    linarith only [hf]
  refine ⟨htr_init ▸ tr_bd, (walkDist_cast_start_err htr_init tr_bd).trans htr_wd_bd, ?_⟩
  rw [maxPos_cast_start htr_init]
  linarith only [htr_bd_max, hu_eq]

private lemma b1_thirteen_halves_u_structure {s : CamelState}
    (t : CamelTrace 1 (initialState (13 / 2 : ℝ)) s)
    (hs_pos : s.pos = 0) (ht_max : 25 / 12 ≤ t.maxPos) :
    ∃ (su : CamelState) (tr_u : CamelTrace 1 (initialState (13 / 2 : ℝ)) su),
      su.pos = 7 / 6 ∧ su.stomach = 1 ∧
      su.allBananas = Finsupp.single 1 1 + Finsupp.single (7 / 6) 1 ∧
      tr_u.walkDist = 7 / 2 ∧ tr_u.maxPos ≤ 7 / 6 := by
  have hB : 0 < 1 := one_pos
  have hv0 : (initialState (13 / 2 : ℝ)).Valid 1 := initialState_valid 1 (by norm_num)
  have ht_max_eq : t.maxPos = 25 / 12 := by
    have hub := round_trip_upper_bound (B := 1) one_pos (by norm_num) ⟨s, t, hs_pos, le_rfl⟩
    linarith [invPotential_thirteen_halves]
  let T : ℝ := t.maxPos
  have hT_eq : T = 25 / 12 := ht_max_eq
  rcases exists_split_maxPos_ret t with ⟨sc, t_out, t_ret, hsc_pos, _, hret_max⟩
  have hv_sc : sc.Valid 1 := t_out.valid hv0
  rcases exists_return_checkpoint_near_half hB hv_sc t_ret hs_pos (by linarith)
      (by linarith) with
    ⟨sz, t_cz, t_zs, hsz1, hsz_ge, hsz_le, hcz_ge, hcz_sum⟩
  have hcz_ge_dist : T - sz.pos ≤ t_cz.walkDist := by
    have h1 := t_cz.end_sub_start_le_walkDist; rw [hsc_pos] at h1
    exact le_trans (by rw [abs_sub_comm]; exact le_abs_self _) h1
  let d₀ : ℝ :=
    if t_cz.walkDist + (T - sz.pos) < 1 then (T - sz.pos) + 1
    else min ((T - sz.pos) + 1) (2 - (T - sz.pos))
  have hd0_ge1 : 1 ≤ d₀ := by
    simp only [d₀]; split_ifs <;> [linarith; exact le_min (by linarith) (by linarith)]
  have hd0_lt_T : d₀ < T := by
    simp only [d₀]; split_ifs
    · linarith
    · have := min_le_right ((T - sz.pos) + 1) (2 - (T - sz.pos)); linarith
  have hTout_wd : T ≤ t_out.walkDist := by
    have h1 := t_out.end_sub_start_le_walkDist
    rw [hsc_pos, initialState_thirteen_halves_pos, sub_zero] at h1
    exact le_trans (le_abs_self _) h1
  have hst0 : (initialState (13 / 2 : ℝ)).stomach ≤ 1 := by
    rw [initialState_thirteen_halves_stomach]; norm_num
  rcases exists_unit_stomach_window_of_walkDist hv0 t_out hst0 hd0_ge1
      (le_trans (le_of_lt hd0_lt_T) hTout_wd) with
    ⟨sx, t_0x, t_xc, hsx1, hxc_gt, hxc_le⟩
  have hv_sx : sx.Valid 1 := t_0x.valid hv0
  have hv_sz : sz.Valid 1 := (t_xc.append t_cz).valid hv_sx
  let t_xz : CamelTrace 1 sx sz := t_xc.append t_cz
  have hxz_wd : t_xz.walkDist = t_xc.walkDist + t_cz.walkDist := CamelTrace.walkDist_append _ _
  have hxz_fuel := t_xz.totalFuel_eq
  simp only [CamelState.totalFuel_def, hsx1, hsz1, hxz_wd] at hxz_fuel
  have hban_xz := t_xz.totalBananas_sub_eatenCount
  have hwd_eq_eaten : t_xz.walkDist = (t_xz.eatenCount : ℝ) := by
    have : (sz.totalBananas : ℝ) + (t_xz.eatenCount : ℝ) = (sx.totalBananas : ℝ) := by
      exact_mod_cast hban_xz
    linarith [hxz_fuel]
  have hk_ge_1 : 1 ≤ t_xz.eatenCount := by
    have hk_gt : (0 : ℝ) < (t_xz.eatenCount : ℝ) := by
      simp only [d₀] at hxc_gt; split_ifs at hxc_gt
      · linarith [t_cz.walkDist_nonneg]
      · rcases min_cases ((T - sz.pos) + 1) (2 - (T - sz.pos)) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
          [rw [hm] at hxc_gt; rw [hm] at hxc_gt] <;> linarith [t_cz.walkDist_nonneg]
    exact Nat.cast_pos.mp hk_gt
  have hd0_le_1 : d₀ ≤ (T - sz.pos) + 1 := by
    simp only [d₀]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
  have hd0_le_2 : d₀ ≤ 2 - (T - sz.pos) := by
    simp only [d₀]; split_ifs <;> [linarith; exact min_le_right _ _]
  have htrace_ge : TraceAll (fun q ↦ sz.pos - 1 ≤ q.pos) t_xz := by
    refine TraceAll.append (t_xc.traceAll_of_end_walkDist_le ?_) hcz_ge
    rw [hsc_pos]
    linarith only [hxc_le, hd0_le_1]
  have htrace_sum : TraceAll (fun q ↦ (T - q.pos) + (T - sz.pos) ≤ 2) t_xz := by
    refine TraceAll.append ?_
      (TraceAll.mono (fun q hq ↦ by rw [hsc_pos] at hq; norm_num at hq; linarith) hcz_sum)
    apply t_xc.traceAll_of_splits; intro q ta tb _
    have h1 := tb.end_sub_start_le_walkDist; rw [hsc_pos] at h1
    have hTq : T - q.pos ≤ tb.walkDist := le_trans (le_abs_self _) h1
    linarith [ta.walkDist_nonneg]
  rcases t_xz.allBananas_mapDomain_of_traceAll (sz.pos - 1) htrace_ge with
    ⟨e0, he0_le, he0_sum, he0_sup, hmap_xz⟩
  have he0_ne : e0.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hemp
    subst hemp; simp at he0_sum; omega
  let y : ℝ := e0.support.min' he0_ne
  rcases he0_sup y (Finset.min'_mem e0.support he0_ne) with ⟨sy, t_x1, hsy, hpfx_x1⟩
  have hy_nonneg : 0 ≤ y := hsy ▸ (t_x1.valid hv_sx).1
  have hy_ge_sz1 : sz.pos - 1 ≤ y := hsy ▸ htrace_ge.of_isTracePrefix hpfx_x1
  have hy_sum_le : (T - y) + (T - sz.pos) ≤ 2 := hsy ▸ htrace_sum.of_isTracePrefix hpfx_x1
  have hsx_ge_sz1 : sz.pos - 1 ≤ sx.pos := htrace_ge.start
  have hsx_sum_le : (T - sx.pos) + (T - sz.pos) ≤ 2 := htrace_sum.start
  let u : ℝ := min sx.pos (min y sz.pos)
  have hu_nonneg : 0 ≤ u := le_min hv_sx.1 (le_min hy_nonneg hv_sz.1)
  have hu_le_x : u ≤ sx.pos := min_le_left _ _
  have hu_le_y : u ≤ y := le_trans (min_le_right _ _) (min_le_left _ _)
  have hu_le_z : u ≤ sz.pos := le_trans (min_le_right _ _) (min_le_right _ _)
  have hsz_sub_u : sz.pos - 1 ≤ u := le_min hsx_ge_sz1 (le_min hy_ge_sz1 (by linarith))
  have hu_sum_le : (T - u) + (T - sz.pos) ≤ 2 := by
    simp only [u, min_def]; split_ifs <;> linarith
  have htr_init : truncateState u (initialState (13 / 2 : ℝ)) = initialState (13 / 2 : ℝ) :=
    truncateState_initialState hu_nonneg
  let su : CamelState := truncateState u sx
  have htr_sx : CamelTrace 1 (initialState (13 / 2 : ℝ)) su :=
    htr_init ▸ truncateTrace hu_nonneg hv0 t_0x
  have hpot_u_upper : statePotential 1 su ≤ 5 := by
    have h1 := statePotential_le_at_unit_stomach hB (by norm_num : (1 : ℝ) ≤ 13 / 2) htr_sx hsx1
    have h5 : (13 / 2 : ℝ) - 1 - ((1 : ℕ) : ℝ) / 2 = 5 := by norm_num
    linarith [h1, h5]
  have hrem_map :
      (sx.allBananas - e0).mapDomain (fun v ↦ min v (sz.pos - 1)) =
      sz.allBananas.mapDomain (fun v ↦ min v (sz.pos - 1)) := by
    have hsub_sx : sx.allBananas = e0 + (sx.allBananas - e0) := (add_tsub_cancel_of_le he0_le).symm
    have h1 := hmap_xz
    conv_lhs at h1 => rw [Finsupp.mapDomain_add, add_comm]
    conv_rhs at h1 => rw [hsub_sx, Finsupp.mapDomain_add]
    exact (add_left_cancel h1).symm
  have hrem_sum :
      ((sx.allBananas - e0).sum fun x k ↦ (k : ℝ) * potential 1 (min x (sz.pos - 1))) =
      sz.allBananas.sum fun x k ↦ (k : ℝ) * potential 1 (min x (sz.pos - 1)) := by
    have h1 := congrArg (fun f : ℝ →₀ ℕ ↦ f.sum fun z k ↦ (k : ℝ) * potential 1 z) hrem_map
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
      Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)] at h1
    exact h1
  have htrunc_ge_both :
      ((t_xz.eatenCount : ℝ) - 1 / 2) * potential 1 u +
      (sz.allBananas.sum fun x k ↦ (k : ℝ) * potential 1 (min x (sz.pos - 1))) ≤
      statePotential 1 su := by
    have hsub_sx : sx.allBananas = e0 + (sx.allBananas - e0) := (add_tsub_cancel_of_le he0_le).symm
    have he1 : (t_xz.eatenCount : ℝ) * potential 1 u ≤
        e0.sum fun x k ↦ (k : ℝ) * potential 1 (min x u) := by
      have h1 : e0.sum (fun _ k ↦ (k : ℝ) * potential 1 u) ≤
          e0.sum (fun x k ↦ (k : ℝ) * potential 1 (min x u)) := by
        apply Finsupp.sum_le_sum; intro x hx
        exact mul_le_mul_of_nonneg_left
          (potential_mono one_pos (le_min (le_trans hu_le_y (Finset.min'_le _ _ hx)) le_rfl))
          (Nat.cast_nonneg _)
      rw [← Finsupp.sum_mul, ← Nat.cast_finsupp_sum, he0_sum] at h1
      exact h1
    have hrem1 : ((sx.allBananas - e0).sum fun x k ↦ (k : ℝ) * potential 1 (min x (sz.pos - 1))) ≤
        (sx.allBananas - e0).sum fun x k ↦ (k : ℝ) * potential 1 (min x u) :=
      Finsupp.sum_le_sum (fun x _ ↦
        mul_le_mul_of_nonneg_left (potential_mono one_pos (min_le_min_left x hsz_sub_u))
          (Nat.cast_nonneg _))
    have hs_split :
        (e0.sum fun x k ↦ (k : ℝ) * potential 1 (min x u)) +
        ((sx.allBananas - e0).sum fun x k ↦ (k : ℝ) * potential 1 (min x u)) =
        sx.allBananas.sum fun x k ↦ (k : ℝ) * potential 1 (min x u) := by
      conv_rhs => rw [hsub_sx]
      exact (Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)).symm
    simp only [su, CamelState.statePotential_eq_allBananas, CamelState.allBananas_truncateState,
      truncateState_pos, min_eq_right hu_le_x, Nat.cast_one]
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)]
    linarith [hrem_sum, he1, hrem1, hs_split]
  have hsz_gt1 : 1 < sz.pos := by linarith
  have hp1_val : potential 1 (1 : ℝ) = 3 := by rw [potential_one]; norm_num
  have hpot_z_low : 1 / 2 * potential 1 sz.pos ≤
      (sz.allBananas.sum fun x k ↦ (k : ℝ) * potential 1 (min x (sz.pos - 1))) +
        (if sz.pos ≤ 2 then (1 / 2 : ℝ) * potential 1 (sz.pos - 1) else 3 / 2) := by
    by_cases hsz2 : sz.pos ≤ 2
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsz2))]
      exact sz_level_bound_le_two hv_sz hs_pos t_zs hsz1 hsz_gt1 hsz2
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hsz2 h))]
      have hr := round_trip_level_sum hB hv_sz hs_pos t_zs hsz1 hsz_gt1
      norm_num at hr; exact hr
  have hk_eq1 : t_xz.eatenCount = 1 := by
    by_contra hne
    have hk2 : 2 ≤ t_xz.eatenCount := by omega
    have hk2R : (2 : ℝ) ≤ (t_xz.eatenCount : ℝ) := by exact_mod_cast hk2
    have h1 : ((3 : ℝ) / 2) * potential 1 u ≤ ((t_xz.eatenCount : ℝ) - 1 / 2) * potential 1 u :=
      mul_le_mul_of_nonneg_right (by linarith) (potential_nonneg one_pos u)
    have hp2 : potential 1 (2 : ℝ) = 9 :=
      (potential_one_value 2).2 (by norm_num) le_rfl |>.trans (by norm_num)
    by_cases hsz2 : sz.pos ≤ 2
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsz2))] at hpot_z_low
      have hdiff : potential 1 sz.pos - potential 1 (sz.pos - 1) =
          2 * potential 1 (sz.pos - 1) := by
        have hadd := potential_add_one one_pos (sz.pos - 1)
        simp only [sub_add_cancel] at hadd; linarith
      have hcomb : 3 / 2 * potential 1 u + potential 1 (sz.pos - 1) ≤ 5 := by
        linarith [hpot_u_upper, htrunc_ge_both, hpot_z_low, h1, hdiff]
      have hpsz : potential 1 (sz.pos - 1) = 1 + 2 * (sz.pos - 1) :=
        (potential_one_value (sz.pos - 1)).1 (by linarith) (by linarith)
      by_cases hu1 : 1 ≤ u
      · have hpu : 3 ≤ potential 1 u := by
          have hm := potential_mono one_pos hu1
          linarith
        have hpz : 1 ≤ potential 1 (sz.pos - 1) := by
          have h0 : potential 1 (0 : ℝ) = 1 := potential_zero (1 : ℝ)
          have hm := potential_mono one_pos (by linarith : (0 : ℝ) ≤ sz.pos - 1)
          linarith
        linarith [hcomb, hpu, hpz]
      · push Not at hu1
        have hpu : potential 1 u = 1 + 2 * u := (potential_one_value u).1 hu_nonneg (le_of_lt hu1)
        linarith [hcomb, hpu, hpsz, hu_sum_le, hsz_sub_u, hT_eq]
    · push Not at hsz2
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le_of_gt hsz2 h))] at hpot_z_low
      have hu1 : 1 < u := by linarith [hsz_sub_u, hsz2]
      have hpu : 3 < potential 1 u := by linarith [potential_strictMono one_pos hu1, hp1_val]
      have hpz : 9 < potential 1 sz.pos := by linarith [potential_strictMono one_pos hsz2, hp2]
      linarith [hpot_u_upper, htrunc_ge_both, hpot_z_low, h1, hpu, hpz]
  have hd0_lt1 : t_cz.walkDist + (T - sz.pos) < 1 := by
    by_contra hge; push Not at hge
    have hd0_eq : d₀ = min ((T - sz.pos) + 1) (2 - (T - sz.pos)) := by
      simp only [d₀, ite_eq_right_iff]; intro hlt; linarith
    rw [hd0_eq] at hxc_gt
    have hxz_wd1 : t_xc.walkDist + t_cz.walkDist = 1 := by
      rw [← hxz_wd, hwd_eq_eaten, hk_eq1]; norm_num
    rcases min_cases ((T - sz.pos) + 1) (2 - (T - sz.pos)) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
      [rw [hm] at hxc_gt; rw [hm] at hxc_gt] <;> linarith [t_cz.walkDist_nonneg]
  have hxz_wd1 : t_xc.walkDist + t_cz.walkDist = 1 := by
    rw [← hxz_wd, hwd_eq_eaten, hk_eq1]; norm_num
  have htrace_B : TraceAll (fun q ↦ (T - q.pos) + (T - sz.pos) ≤ 1) t_xz := by
    refine TraceAll.append ?_ ?_
    · apply t_xc.traceAll_of_splits; intro q ta tb _
      have h1 := tb.end_sub_start_le_walkDist; rw [hsc_pos] at h1
      have hTq : T - q.pos ≤ tb.walkDist := le_trans (le_abs_self _) h1
      linarith [ta.walkDist_nonneg, hxz_wd1, hcz_ge_dist]
    · apply t_cz.traceAll_of_splits; intro q ta tb _
      have h1 := ta.end_sub_start_le_walkDist; rw [hsc_pos] at h1
      have hTq : T - q.pos ≤ ta.walkDist :=
        le_trans (by rw [abs_sub_comm]; exact le_abs_self _) h1
      linarith [tb.walkDist_nonneg, hd0_lt1]
  have hsx_B : (T - sx.pos) + (T - sz.pos) ≤ 1 := htrace_B.start
  have hy_B : (T - y) + (T - sz.pos) ≤ 1 := hsy ▸ htrace_B.of_isTracePrefix hpfx_x1
  have hu_B : (T - u) + (T - sz.pos) ≤ 1 := by simp only [u, min_def]; split_ifs <;> linarith
  have hT_mid : 19 / 12 ≤ (u + sz.pos) / 2 := by linarith [hu_B, hT_eq]
  have h1_eaten :
      (1 / 2 : ℝ) * potential 1 u = ((t_xz.eatenCount : ℝ) - 1 / 2) * potential 1 u := by
    rw [hk_eq1]; norm_num
  have hpot_sum_le : 1 / 2 * potential 1 u + 1 / 2 * potential 1 sz.pos ≤ 13 / 2 := by
    by_cases hsz2 : sz.pos ≤ 2
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsz2))] at hpot_z_low
      have hp_le3 : potential 1 (sz.pos - 1) ≤ 3 := by
        linarith [potential_mono one_pos (by linarith : sz.pos - 1 ≤ 1), hp1_val]
      linarith [hpot_u_upper, htrunc_ge_both, hpot_z_low, h1_eaten, hp_le3]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hsz2 h))] at hpot_z_low
      linarith [hpot_u_upper, htrunc_ge_both, hpot_z_low, h1_eaten]
  have hz_le2_bd : sz.pos ≤ 2 → 1 / 2 * potential 1 u + 1 / 2 * potential 1 sz.pos ≤
      5 + 1 / 2 * potential 1 (sz.pos - 1) := by
    intro hsz2
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsz2))] at hpot_z_low
    linarith [hpot_u_upper, htrunc_ge_both, hpot_z_low, h1_eaten]
  rcases u_sz_forced hu_nonneg hsz_gt1 hT_mid hpot_sum_le hz_le2_bd with ⟨hsz_eq2, hu_eq⟩
  have hpot_u_4 : potential 1 u = 4 := by
    rw [hu_eq]
    exact ((potential_one_value (7 / 6 : ℝ)).2 (by norm_num) (by norm_num)).trans (by norm_num)
  have hsz_le2 : sz.pos ≤ 2 := le_of_eq hsz_eq2
  have hpot_2 : potential 1 (2 : ℝ) = 9 :=
    (potential_one_value 2).2 (by norm_num) le_rfl |>.trans (by norm_num)
  have hp_sz1 : potential 1 ((2 : ℝ) - 1) = 3 := by rw [show (2 : ℝ) - 1 = 1 by norm_num, hp1_val]
  have hpot_z_2 :
      9 / 2 ≤ (sz.allBananas.sum fun x k ↦ (k : ℝ) * potential 1 (min x (sz.pos - 1))) + 3 / 2 := by
    have h1 := sz_level_bound_le_two hv_sz hs_pos t_zs hsz1 hsz_gt1 hsz_le2
    have hl : potential 1 sz.pos = 9 := by rw [hsz_eq2, hpot_2]
    have hr : potential 1 (sz.pos - 1) = 3 := by rw [hsz_eq2]; exact hp_sz1
    linarith
  have hpot_su_eq5 : statePotential 1 su = 5 := by
    linarith [hpot_u_upper, htrunc_ge_both, hpot_u_4, h1_eaten, hpot_z_2]
  have hsz_all_sum3 :
      (sz.allBananas.sum fun x k ↦ (k : ℝ) * potential 1 (min x (sz.pos - 1))) = 3 := by
    linarith [hpot_u_upper, htrunc_ge_both, hpot_u_4, h1_eaten, hpot_z_2]
  have hsu_pos : su.pos = 7 / 6 := by
    change (truncateState u sx).pos = 7 / 6
    rw [truncateState_pos, min_eq_right hu_le_x, hu_eq]
  have hsu_st : su.stomach = 1 := by simpa [su] using hsx1
  have h_e0_single_val : e0 = Finsupp.single y 1 := by
    have hsum1 : e0.sum (fun _ k ↦ k) = 1 := by rw [he0_sum, hk_eq1]
    have hy_val : e0 y = 1 := by
      have hy_le : e0 y ≤ e0.sum (fun _ k ↦ k) :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.min'_mem e0.support he0_ne)
      have hy_pos : 0 < e0 y :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.min'_mem e0.support he0_ne))
      omega
    ext z; by_cases hz : z = y
    · subst hz; simp [hy_val]
    · have hz0 : e0 z = 0 := by
        by_contra hnz
        have hpair : ({y, z} : Finset ℝ) ⊆ e0.support := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.min'_mem e0.support he0_ne
          · exact Finsupp.mem_support_iff.mpr hnz
        have hsum2 : e0 y + e0 z ≤ e0.sum (fun _ k ↦ k) :=
          calc e0 y + e0 z = ∑ w ∈ ({y, z} : Finset ℝ), e0 w := (Finset.sum_pair (Ne.symm hz)).symm
            _ ≤ ∑ w ∈ e0.support, e0 w :=
                Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ ↦ Nat.zero_le _)
        have hzp : 0 < e0 z := Nat.pos_of_ne_zero hnz
        omega
      simp [hz, hz0]
  have hsu_sum7 : su.allBananas.sum (fun x k ↦ (k : ℝ) * potential 1 x) = 7 := by
    have h1 := CamelState.statePotential_eq_allBananas 1 su
    rw [Nat.cast_one, hpot_su_eq5, hsu_pos,
      show potential 1 (7 / 6 : ℝ) = 4 by simpa [hu_eq] using hpot_u_4] at h1
    linarith
  have h_e0_sx_le_sz :
      (sx.allBananas - e0).sum (fun z k ↦ (k : ℝ) * potential 1 (min z u)) = 3 := by
    have hsub_sx : sx.allBananas = e0 + (sx.allBananas - e0) := (add_tsub_cancel_of_le he0_le).symm
    have hs_map : su.allBananas.sum (fun z k ↦ (k : ℝ) * potential 1 z) =
        sx.allBananas.sum (fun z k ↦ (k : ℝ) * potential 1 (min z u)) := by
      simp only [su, CamelState.allBananas_truncateState]
      exact Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)
    rw [hs_map] at hsu_sum7
    conv_lhs at hsu_sum7 => rw [hsub_sx]
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)] at hsu_sum7
    have he0_pot : e0.sum (fun z k ↦ (k : ℝ) * potential 1 (min z u)) = 4 := by
      rw [h_e0_single_val, Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul,
        min_eq_right hu_le_y, hpot_u_4]
    linarith
  have hrem_map_eq : (sx.allBananas - e0).mapDomain (fun v ↦ min v u) =
      sz.allBananas.mapDomain (fun v ↦ min v (sz.pos - 1)) := by
    have heq_fn : ∀ x ∈ (sx.allBananas - e0).support, min x u = min x (sz.pos - 1) := by
      intro x hx
      by_cases hx_le : x ≤ sz.pos - 1
      · rw [min_eq_left hx_le, min_eq_left (le_trans hx_le hsz_sub_u)]
      · push Not at hx_le; exfalso
        have hk1 : (1 : ℝ) ≤ ((sx.allBananas - e0) x : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
        have h1 : (1 : ℝ) * potential 1 (min x u) ≤
            (sx.allBananas - e0).sum fun z k ↦ (k : ℝ) * potential 1 (min z u) :=
          le_trans (mul_le_mul_of_nonneg_right hk1 (potential_nonneg one_pos _))
            (Finset.single_le_sum
              (f := fun z ↦ ((sx.allBananas - e0) z : ℝ) * potential 1 (min z u))
              (fun z _ ↦ mul_nonneg (Nat.cast_nonneg _) (potential_nonneg one_pos _)) hx)
        have hgt3 : 3 < potential 1 (min x u) := by
          have h1lt : 1 < min x u := lt_min (by linarith) (by linarith)
          linarith [potential_strictMono one_pos h1lt, hp1_val]
        linarith
    rw [Finsupp.mapDomain_congr heq_fn, hrem_map]
  have hsz_support_1 :
      sz.allBananas.mapDomain (fun v ↦ min v (sz.pos - 1)) = Finsupp.single 1 1 := by
    let f := sz.allBananas.mapDomain (fun v ↦ min v (sz.pos - 1))
    have hc_ge1 : 1 ≤ countGe 1 sz.allBananas := by
      have hilt : ((1 : ℕ) : ℝ) + max 0 (sz.stomach - 1) < sz.pos := by
        rw [hsz1, sub_self, max_self, add_zero, hsz_eq2]; norm_num
      have hc := countGe_bound_of_reach_zero hs_pos 1 t_zs hv_sz (by linarith) hilt
      rwa [hsz1, sub_self, max_self, sub_zero, hsz_eq2, Nat.cast_one,
        show (2 : ℝ) - 1 = 1 by norm_num] at hc
    have hf1_pos : 1 ≤ f 1 := by
      have hcnt : f 1 = countGe 1 sz.allBananas := by
        have hsum_eq :
            f.sum (fun z k ↦ if z = 1 then k else 0) =
            sz.allBananas.sum (fun x k ↦ if min x (sz.pos - 1) = 1 then k else 0) :=
          Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> rfl)
        rw [Finsupp.sum_ite_eq'] at hsum_eq
        simp only [Finsupp.mem_support_iff, ne_eq, ite_not] at hsum_eq
        have hl : (if f 1 = 0 then 0 else f 1) = f 1 := by split_ifs <;> omega
        rw [hl] at hsum_eq
        rw [hsum_eq, countGe_def]
        refine Finsupp.sum_congr (fun x _ ↦ ?_)
        have hiff : min x (sz.pos - 1) = 1 ↔ 1 ≤ x := by
          rw [hsz_eq2, show (2 : ℝ) - 1 = 1 by norm_num, min_eq_right_iff]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 (hiff.mp h1)
        · exfalso; exact h1 (hiff.mpr h2)
        · rfl
      omega
    have hf_sum : f.sum (fun z k ↦ (k : ℝ) * potential 1 z) = 3 := by
      simp only [f]
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)]
      exact hsz_all_sum3
    have hf_nonneg : ∀ z ∈ f.support, 0 ≤ z := by
      intro z hz
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hz) with ⟨v, hv, rfl⟩
      rw [CamelState.allBananas_def] at hv
      exact le_min (by
        rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv1 | hv2
        · have := Finsupp.support_single_subset hv1
          simp only [Finset.mem_singleton] at this; subst this; exact hv_sz.1
        · exact hv_sz.2.2.2.2 v hv2) (by linarith)
    exact finsupp_single_one_of_sum_three f hf1_pos hf_nonneg hf_sum
  have hsu_all : su.allBananas = Finsupp.single 1 1 + Finsupp.single (7 / 6 : ℝ) 1 := by
    have hsub_sx : sx.allBananas = e0 + (sx.allBananas - e0) := (add_tsub_cancel_of_le he0_le).symm
    have hmap_e0 : e0.mapDomain (fun v ↦ min v u) = Finsupp.single (7 / 6 : ℝ) 1 := by
      rw [h_e0_single_val, Finsupp.mapDomain_single, min_eq_right hu_le_y, hu_eq]
    calc su.allBananas
        = sx.allBananas.mapDomain (fun v ↦ min v u) := CamelState.allBananas_truncateState u sx
      _ = e0.mapDomain (fun v ↦ min v u) + (sx.allBananas - e0).mapDomain (fun v ↦ min v u) := by
          conv_lhs => rw [hsub_sx, Finsupp.mapDomain_add]
      _ = Finsupp.single (7 / 6 : ℝ) 1 + Finsupp.single 1 1 := by
          rw [hmap_e0, hrem_map_eq, hsz_support_1]
      _ = Finsupp.single 1 1 + Finsupp.single (7 / 6 : ℝ) 1 := add_comm _ _
  have hsu_tot : su.totalBananas = 2 := by
    have hsum_all : su.allBananas.sum (fun _ k ↦ k) = su.totalBananas := by
      rw [CamelState.allBananas_def, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, CamelState.totalBananas_def, CamelState.totalStocks_def]
    rw [← hsum_all, hsu_all, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  rcases finish_tr_u_err hv0 t_0x hu_eq hsu_st hsu_tot with ⟨tr_u, htr_wd, htr_max⟩
  exact ⟨su, tr_u, hsu_pos, hsu_st, hsu_all, htr_wd, htr_max⟩

private noncomputable def linearPos_err (B : ℕ) (s : CamelState) : ℝ :=
  s.stocks.sum (fun x n ↦ (n : ℝ) * x) + (s.back : ℝ) * s.pos - ((B : ℝ) / 2) * s.pos

private lemma linearPos_eq_allBananas_err (B : ℕ) (s : CamelState) :
    linearPos_err B s = s.allBananas.sum (fun x k ↦ (k : ℝ) * x) - ((B : ℝ) / 2) * s.pos := by
  rw [linearPos_err, CamelState.allBananas_def,
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
    Finsupp.sum_single_index (by simp)]
  ring

private noncomputable def eatenPosSum_err {B : ℕ} {a b : CamelState} : CamelTrace B a b → ℝ
  | .nil _ => 0
  | .cons h t => (if h.eaten = 1 then a.pos else 0) + eatenPosSum_err t

private lemma eatenPosSum_nonneg_err {B : ℕ} {a b : CamelState} (hv : a.Valid B)
    (t : CamelTrace B a b) : 0 ≤ eatenPosSum_err t := by
  induction t with
  | nil _ => exact le_rfl
  | @cons s₁ _ _ h _ ih =>
    simp only [eatenPosSum_err]
    exact add_nonneg (by split_ifs; exacts [hv.1, le_rfl]) (ih (h.valid hv))

private lemma linearPos_step_le_eaten_err {B : ℕ} {s₁ s₂ : CamelState}
    (hv : s₁.Valid B) (h : CamelStep B s₁ s₂) :
    linearPos_err B s₂ ≤
      linearPos_err B s₁ + ((B : ℝ) / 2) * h.dist - (if h.eaten = 1 then s₁.pos else 0) := by
  rcases hv with ⟨_, _, _, hb, _⟩
  cases h with
  | drop k hk =>
    simp only [CamelStep.dist_drop, CamelStep.eaten_drop]
    norm_num
    unfold linearPos_err
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
      Finsupp.sum_single_index (by simp)]
    push_cast [Nat.cast_sub hk]
    linarith
  | pickUp k _ hs =>
    simp only [CamelStep.dist_pickUp, CamelStep.eaten_pickUp]
    norm_num
    have hsplit : s₁.stocks =
        (s₁.stocks - Finsupp.single s₁.pos k) + Finsupp.single s₁.pos k := by
      ext x; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hx : x = s₁.pos <;> simp [hx, Nat.sub_add_cancel, hs]
    unfold linearPos_err
    conv_rhs => rw [hsplit]
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
      Finsupp.sum_single_index (by simp)]
    push_cast
    linarith
  | eatFromBack _ hb1 =>
    simp only [CamelStep.dist_eatFromBack, CamelStep.eaten_eatFromBack]
    unfold linearPos_err
    push_cast [Nat.cast_sub hb1]
    norm_num
    linarith
  | eatFromStock _ hs1 =>
    simp only [CamelStep.dist_eatFromStock, CamelStep.eaten_eatFromStock]
    have hsplit : s₁.stocks =
        (s₁.stocks - Finsupp.single s₁.pos 1) + Finsupp.single s₁.pos 1 := by
      ext x; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hx : x = s₁.pos <;> simp [hx, Nat.sub_add_cancel, hs1]
    unfold linearPos_err
    conv_rhs => rw [hsplit]
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
      Finsupp.sum_single_index (by simp)]
    norm_num
    linarith
  | walk x' _ _ =>
    simp only [CamelStep.dist_walk, CamelStep.eaten_walk]
    unfold linearPos_err
    have hbR : (s₁.back : ℝ) ≤ B := Nat.cast_le.mpr hb
    have hb0 : (0 : ℝ) ≤ s₁.back := Nat.cast_nonneg _
    have hdiff :
        (s₁.stocks.sum (fun x n ↦ (n : ℝ) * x) + (s₁.back : ℝ) * x' - ((B : ℝ) / 2) * x') -
        (s₁.stocks.sum (fun x n ↦ (n : ℝ) * x) + (s₁.back : ℝ) * s₁.pos -
          ((B : ℝ) / 2) * s₁.pos) =
        ((s₁.back : ℝ) - (B : ℝ) / 2) * (x' - s₁.pos) := by ring
    norm_num
    rcases le_total s₁.pos x' with hle | hge
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      nlinarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hge)]
      nlinarith

private lemma linearPos_trace_le_eaten_err {B : ℕ} {a b : CamelState} (hv : a.Valid B)
    (t : CamelTrace B a b) :
    linearPos_err B b ≤
      linearPos_err B a + ((B : ℝ) / 2) * t.walkDist - eatenPosSum_err t := by
  induction t with
  | nil _ => simp [CamelTrace.walkDist_nil, eatenPosSum_err]
  | @cons s₁ _ _ h tr ih =>
    simp only [CamelTrace.walkDist_cons, eatenPosSum_err]
    have h1 := linearPos_step_le_eaten_err hv h
    have h2 := ih (h.valid hv)
    linarith

private lemma exists_split_eaten_first_err {B : ℕ} {a b : CamelState}
    (t : CamelTrace B a b) (he : 1 ≤ t.eatenCount) :
    ∃ (sa sb : CamelState) (t₁ : CamelTrace B a sa) (h : CamelStep B sa sb)
      (t₂ : CamelTrace B sb b),
      t₁.eatenCount = 0 ∧ h.eaten = 1 ∧ sb.pos = sa.pos ∧ sa.stomach ≤ 1 ∧
      t.eatenCount = 1 + t₂.eatenCount ∧ t.walkDist = t₁.walkDist + t₂.walkDist ∧
      eatenPosSum_err t = sa.pos + eatenPosSum_err t₂ ∧
      (1 ≤ t.maxPos → 1 ≤ t₁.maxPos ∨ 1 ≤ t₂.maxPos) := by
  induction t with
  | nil _ => simp [CamelTrace.eatenCount_nil] at he
  | @cons s₁ _ _ h tr ih =>
    simp only [CamelTrace.eatenCount_cons] at he
    cases h with
    | drop k hk =>
      rcases ih (by simpa using he) with
        ⟨sa, sb, t₁, heStep, t₂, he1, heh, hsb, hst, hec, hwd, heps, hmax⟩
      refine ⟨sa, sb, .cons (.drop s₁ k hk) t₁, heStep, t₂,
        by simp [CamelTrace.eatenCount_cons, he1], heh, hsb, hst,
        by simp [CamelTrace.eatenCount_cons, hec],
        by simp [CamelTrace.walkDist_cons, hwd],
        by simp [eatenPosSum_err, heps], fun hm ↦ ?_⟩
      rw [CamelTrace.maxPos_cons] at hm
      rcases le_max_iff.mp hm with h1 | h2
      · left; rw [CamelTrace.maxPos_cons]; exact le_max_of_le_left h1
      · rcases hmax h2 with ht1 | ht2
        · left; rw [CamelTrace.maxPos_cons]; exact le_max_of_le_right ht1
        · right; exact ht2
    | pickUp k hk hs =>
      rcases ih (by simpa using he) with
        ⟨sa, sb, t₁, heStep, t₂, he1, heh, hsb, hst, hec, hwd, heps, hmax⟩
      refine ⟨sa, sb, .cons (.pickUp s₁ k hk hs) t₁, heStep, t₂,
        by simp [CamelTrace.eatenCount_cons, he1], heh, hsb, hst,
        by simp [CamelTrace.eatenCount_cons, hec],
        by simp [CamelTrace.walkDist_cons, hwd],
        by simp [eatenPosSum_err, heps], fun hm ↦ ?_⟩
      rw [CamelTrace.maxPos_cons] at hm
      rcases le_max_iff.mp hm with h1 | h2
      · left; rw [CamelTrace.maxPos_cons]; exact le_max_of_le_left h1
      · rcases hmax h2 with ht1 | ht2
        · left; rw [CamelTrace.maxPos_cons]; exact le_max_of_le_right ht1
        · right; exact ht2
    | walk x' hx' hd =>
      rcases ih (by simpa using he) with
        ⟨sa, sb, t₁, heStep, t₂, he1, heh, hsb, hst, hec, hwd, heps, hmax⟩
      refine ⟨sa, sb, .cons (.walk s₁ x' hx' hd) t₁, heStep, t₂,
        by simp [CamelTrace.eatenCount_cons, he1], heh, hsb, hst,
        by simp [CamelTrace.eatenCount_cons, hec],
        by simp [CamelTrace.walkDist_cons, hwd, add_assoc],
        by simp [eatenPosSum_err, heps], fun hm ↦ ?_⟩
      rw [CamelTrace.maxPos_cons] at hm
      rcases le_max_iff.mp hm with h1 | h2
      · left; rw [CamelTrace.maxPos_cons]; exact le_max_of_le_left h1
      · rcases hmax h2 with ht1 | ht2
        · left; rw [CamelTrace.maxPos_cons]; exact le_max_of_le_right ht1
        · right; exact ht2
    | eatFromBack hst hb =>
      refine ⟨s₁, _, .nil s₁, .eatFromBack s₁ hst hb, tr, rfl, rfl, rfl, hst,
        by simp [CamelTrace.eatenCount_cons],
        by simp [CamelTrace.walkDist_cons, CamelTrace.walkDist_nil],
        by simp [eatenPosSum_err], fun hm ↦ ?_⟩
      rw [CamelTrace.maxPos_cons] at hm
      rcases le_max_iff.mp hm with h1 | h2
      · left; simpa [CamelTrace.maxPos_nil] using h1
      · right; exact h2
    | eatFromStock hst hs =>
      refine ⟨s₁, _, .nil s₁, .eatFromStock s₁ hst hs, tr, rfl, rfl, rfl, hst,
        by simp [CamelTrace.eatenCount_cons],
        by simp [CamelTrace.walkDist_cons, CamelTrace.walkDist_nil],
        by simp [eatenPosSum_err], fun hm ↦ ?_⟩
      rw [CamelTrace.maxPos_cons] at hm
      rcases le_max_iff.mp hm with h1 | h2
      · left; simpa [CamelTrace.maxPos_nil] using h1
      · right; exact h2

private noncomputable def rightPotential_err (s : CamelState) : ℕ :=
  (if s.pos < 1 then 1 else s.back) + countGe 1 s.stocks

private lemma countGe_add_err (r : ℝ) (f g : ℝ →₀ ℕ) :
    countGe r (f + g) = countGe r f + countGe r g := by
  simp only [countGe_def]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> omega)

private lemma countGe_single_err (r x : ℝ) (k : ℕ) :
    countGe r (Finsupp.single x k) = if r ≤ x then k else 0 := by
  rw [countGe_def, Finsupp.sum_single_index (by simp)]

private lemma rightPotential_le_of_monotone_err {a b : CamelState} (hv : a.Valid 1)
    (t : CamelTrace 1 a b) (he : t.eatenCount = 0) (hwd : t.walkDist = b.pos - a.pos) :
    rightPotential_err b ≤ rightPotential_err a := by
  induction t with
  | nil _ => exact le_rfl
  | @cons s₁ s₂ s₃ h tr ih =>
    simp only [CamelTrace.eatenCount_cons, Nat.add_eq_zero_iff] at he
    simp only [CamelTrace.walkDist_cons] at hwd
    have hs12 : s₂.pos - s₁.pos ≤ h.dist := by
      cases h <;> simp [le_abs_self]
    have hs23 : s₃.pos - s₂.pos ≤ tr.walkDist := by
      have := tr.end_sub_start_le_walkDist
      linarith [le_abs_self (s₃.pos - s₂.pos)]
    have htr_wd : tr.walkDist = s₃.pos - s₂.pos := by linarith
    have hstep_pos : s₁.pos ≤ s₂.pos := by
      have : 0 ≤ h.dist := by cases h <;> simp
      linarith
    have hih := ih (h.valid hv) he.2 htr_wd
    refine le_trans hih ?_
    cases h with
    | drop k hk =>
      by_cases h1 : s₁.pos < 1
      · have hn1 : ¬ 1 ≤ s₁.pos := not_le_of_gt h1
        simp only [rightPotential_err, h1, ↓reduceIte, countGe_add_err, countGe_single_err,
          hn1, add_zero]
        exact le_rfl
      · have hle : 1 ≤ s₁.pos := not_lt.mp h1
        simp only [rightPotential_err, h1, ↓reduceIte, countGe_add_err, countGe_single_err, hle]
        omega
    | pickUp k _ hs =>
      have hsplit : s₁.stocks =
          (s₁.stocks - Finsupp.single s₁.pos k) + Finsupp.single s₁.pos k := by
        ext x; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        by_cases hx : x = s₁.pos <;> simp [hx, Nat.sub_add_cancel, hs]
      have hcg := congrArg (countGe 1) hsplit
      rw [countGe_add_err, countGe_single_err] at hcg
      by_cases h1 : s₁.pos < 1
      · have hn1 : ¬ 1 ≤ s₁.pos := not_le_of_gt h1
        simp only [hn1, ↓reduceIte, add_zero] at hcg
        simp only [rightPotential_err, h1, ↓reduceIte]
        omega
      · have hle : 1 ≤ s₁.pos := not_lt.mp h1
        simp only [hle, ↓reduceIte] at hcg
        simp only [rightPotential_err, h1, ↓reduceIte]
        omega
    | eatFromBack _ _ => simp at he
    | eatFromStock _ _ => simp at he
    | walk x' _ _ =>
      have hb1 : s₁.back ≤ 1 := hv.2.2.2.1
      dsimp only at hstep_pos
      by_cases h1 : s₁.pos < 1 <;> by_cases h2 : x' < 1
      · simp only [rightPotential_err, h1, h2, ↓reduceIte]; exact le_rfl
      · simp only [rightPotential_err, h1, h2, ↓reduceIte]; omega
      · exfalso; exact h1 (lt_of_le_of_lt hstep_pos h2)
      · simp only [rightPotential_err, h1, h2, ↓reduceIte]; exact le_rfl

private lemma stock_le_max_maxPos_err {B : ℕ} {a b : CamelState} (t : CamelTrace B a b)
    (M : ℝ) (hM : ∀ x ∈ a.stocks.support, x ≤ M) :
    ∀ x ∈ b.stocks.support, x ≤ max M t.maxPos := by
  induction t generalizing M with
  | nil _ =>
    intro x hx
    exact le_trans (hM x hx) (le_max_left _ _)
  | @cons s₁ s₂ _ h tr ih =>
    have hM2 : ∀ x ∈ s₂.stocks.support, x ≤ max M s₁.pos := by
      cases h with
      | drop k _ =>
        intro x hx
        rcases Finset.mem_union.mp (Finsupp.support_add hx) with hx1 | hx2
        · exact le_trans (hM x hx1) (le_max_left _ _)
        · have hx' := Finsupp.support_single_subset hx2
          simp only [Finset.mem_singleton] at hx'
          rw [hx']; exact le_max_right _ _
      | pickUp _ _ _ =>
        intro x hx; exact le_trans (hM x (Finsupp.support_tsub hx)) (le_max_left _ _)
      | eatFromBack _ _ =>
        intro x hx; exact le_trans (hM x hx) (le_max_left _ _)
      | eatFromStock _ _ =>
        intro x hx; exact le_trans (hM x (Finsupp.support_tsub hx)) (le_max_left _ _)
      | walk _ _ _ =>
        intro x hx; exact le_trans (hM x hx) (le_max_left _ _)
    intro x hx
    rw [CamelTrace.maxPos_cons, ← max_assoc]
    exact ih (max M s₁.pos) hM2 x hx

private lemma maxPos_le_start_add_walkDist_err {B : ℕ} {a b : CamelState}
    (t : CamelTrace B a b) : t.maxPos ≤ a.pos + t.walkDist := by
  induction t with
  | nil a => simp [CamelTrace.maxPos_nil, CamelTrace.walkDist_nil]
  | @cons s₁ s₂ _ h tr ih =>
    simp only [CamelTrace.maxPos_cons, CamelTrace.walkDist_cons]
    have hs12 : s₂.pos - s₁.pos ≤ h.dist := by cases h <;> simp [le_abs_self]
    have hd0 : 0 ≤ h.dist := by cases h <;> simp
    exact max_le (by linarith [tr.walkDist_nonneg]) (by linarith)

private lemma walkDist_ge_of_le_maxPos_err {B : ℕ} {a b : CamelState}
    (t : CamelTrace B a b) {c : ℝ} (hc : c ≤ t.maxPos) :
    (c - a.pos) + (c - b.pos) ≤ t.walkDist := by
  induction t with
  | nil a =>
    simp only [CamelTrace.maxPos_nil, CamelTrace.walkDist_nil] at hc ⊢
    linarith
  | @cons s₁ s₂ s₃ h tr ih =>
    rw [CamelTrace.maxPos_cons] at hc
    rw [CamelTrace.walkDist_cons]
    rcases le_max_iff.mp hc with h1 | h2
    · have hs12 : s₁.pos - s₂.pos ≤ h.dist := by
        cases h with
        | walk x' _ _ =>
          rw [CamelStep.dist_walk, abs_sub_comm]
          exact le_abs_self _
        | _ => simp
      have hs23 : s₂.pos - s₃.pos ≤ tr.walkDist := by
        have := tr.end_sub_start_le_walkDist
        rw [abs_sub_comm] at this
        exact le_trans (le_abs_self _) this
      linarith
    · have hs12 : s₂.pos - s₁.pos ≤ h.dist := by cases h <;> simp [le_abs_self]
      linarith [ih h2]

/-- Explicit counterexample at $N = 13/2$ showing that Theorem 3.3 (`arXiv:2404.02828v1`,
Section 3, p. 11) fails for fractional $N > 6$: for $N = 13/2$, the upper bound
$p_1^{-1}(13/2) + 1/2 = 25/12$ is not attainable in a round trip. -/
theorem theorem_3_3_fractional_counterexample :
    ¬ CanRoundTrip 1 (13 / 2 : ℝ) (invPotential 1 (13 / 2 : ℝ) + 1 / 2) := by
  rw [invPotential_thirteen_halves]
  rintro ⟨s, t, hs_pos, ht_max⟩
  rcases b1_thirteen_halves_u_structure t hs_pos ht_max with
    ⟨su, tr_u, hsu_pos, hsu_st, hsu_all, htr_wd, _⟩
  have hv0 : (initialState (13 / 2 : ℝ)).Valid 1 := initialState_valid 1 (by norm_num)
  have hsu_tot : su.totalBananas = 2 := by
    have hsum_all : su.allBananas.sum (fun _ k ↦ k) = su.totalBananas := by
      rw [CamelState.allBananas_def, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, CamelState.totalBananas_def, CamelState.totalStocks_def]
    rw [← hsum_all, hsu_all, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have hinit_tot : (initialState (13 / 2 : ℝ)).totalBananas = 6 := by
    rw [CamelState.totalBananas_def, CamelState.totalStocks_def, initialState_back,
      initialState_stocks, initialState_thirteen_halves_floor, Finsupp.sum_single_index rfl,
      zero_add]
  have he_u : tr_u.eatenCount = 4 := by
    have hb := tr_u.totalBananas_sub_eatenCount
    omega
  have hlpos_init : linearPos_err 1 (initialState (13 / 2 : ℝ)) = 0 := by
    rw [linearPos_eq_allBananas_err, CamelState.allBananas_def, initialState_back,
      initialState_stocks, initialState_thirteen_halves_pos, initialState_thirteen_halves_floor]
    simp
  have hlpos_su : linearPos_err 1 su = 19 / 12 := by
    rw [linearPos_eq_allBananas_err, hsu_all,
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), hsu_pos]
    norm_num
  have heps_u : eatenPosSum_err tr_u ≤ 1 / 6 := by
    have hl := linearPos_trace_le_eaten_err hv0 tr_u
    rw [hlpos_init, hlpos_su, htr_wd, Nat.cast_one] at hl
    linarith
  rcases exists_split_eaten_first_err tr_u (by omega : 1 ≤ tr_u.eatenCount) with
    ⟨sa0, sb0, t_A, eat0, t_0rem, heA, he_eat0, hsb0_pos, _, he_rem0, hwd_0, heps_0, _⟩
  have hv_sa0 := t_A.valid hv0
  have hv_sb0 := eat0.valid hv_sa0
  rcases exists_split_eaten_first_err t_0rem (by omega : 1 ≤ t_0rem.eatenCount) with
    ⟨sa1, sb1, t_B, eat1, t_1rem, heB, he_eat1, hsb1_pos, hsa1_st, he_rem1, hwd_1, heps_1, _⟩
  have hv_sa1 := t_B.valid hv_sb0
  have hv_sb1 := eat1.valid hv_sa1
  rcases exists_split_eaten_first_err t_1rem (by omega : 1 ≤ t_1rem.eatenCount) with
    ⟨sa2, sb2, t_C, eat2, t_2rem, heC, he_eat2, hsb2_pos, hsa2_st, he_rem2, hwd_2, heps_2, _⟩
  have hv_sa2 := t_C.valid hv_sb1
  have hv_sb2 := eat2.valid hv_sa2
  rcases exists_split_eaten_first_err t_2rem (by omega : 1 ≤ t_2rem.eatenCount) with
    ⟨sa3, sb3, t_D, eat3, t_E, heD, he_eat3, hsb3_pos, hsa3_st, he_rem3, hwd_3, heps_3, _⟩
  have hv_sa3 := t_D.valid hv_sb2
  have hv_sb3 := eat3.valid hv_sa3
  have heE : t_E.eatenCount = 0 := by omega
  have hwd_sum :
      t_A.walkDist + t_B.walkDist + t_C.walkDist + t_D.walkDist + t_E.walkDist = 7 / 2 := by
    linarith
  have heps_sum : sa0.pos + sa1.pos + sa2.pos + sa3.pos ≤ 1 / 6 := by
    have hE0 := eatenPosSum_nonneg_err hv_sb3 t_E
    linarith
  have hsa3_le : sa3.pos ≤ 1 / 6 := by
    linarith [hv_sa0.1, hv_sa1.1, hv_sa2.1]
  have htA_fuel : t_A.walkDist = 1 / 2 - sa0.stomach := by
    have hf := t_A.totalFuel_eq
    have hb := t_A.totalBananas_sub_eatenCount
    rw [heA, add_zero] at hb
    have hbR : (sa0.totalBananas : ℝ) = ((initialState (13 / 2 : ℝ)).totalBananas : ℝ) := by
      exact_mod_cast hb
    rw [initialState_totalFuel, CamelState.totalFuel_def, hbR, hinit_tot] at hf
    linarith
  have htB_fuel : t_B.walkDist = sa0.stomach + 1 - sa1.stomach := by
    have hf := t_B.totalFuel_eq
    have hb := t_B.totalBananas_sub_eatenCount
    rw [heB, add_zero] at hb
    have hsb0_st : sb0.stomach = sa0.stomach + 1 := by
      cases eat0 <;> simp at he_eat0 ⊢
    simp only [CamelState.totalFuel_def] at hf
    have : (sa1.totalBananas : ℝ) = (sb0.totalBananas : ℝ) := by exact_mod_cast hb
    linarith
  have htC_fuel : t_C.walkDist = sa1.stomach + 1 - sa2.stomach := by
    have hf := t_C.totalFuel_eq
    have hb := t_C.totalBananas_sub_eatenCount
    rw [heC, add_zero] at hb
    have hsb1_st : sb1.stomach = sa1.stomach + 1 := by
      cases eat1 <;> simp at he_eat1 ⊢
    simp only [CamelState.totalFuel_def] at hf
    have : (sa2.totalBananas : ℝ) = (sb1.totalBananas : ℝ) := by exact_mod_cast hb
    linarith
  have htD_fuel : t_D.walkDist = sa2.stomach + 1 - sa3.stomach := by
    have hf := t_D.totalFuel_eq
    have hb := t_D.totalBananas_sub_eatenCount
    rw [heD, add_zero] at hb
    have hsb2_st : sb2.stomach = sa2.stomach + 1 := by
      cases eat2 <;> simp at he_eat2 ⊢
    simp only [CamelState.totalFuel_def] at hf
    have : (sa3.totalBananas : ℝ) = (sb2.totalBananas : ℝ) := by exact_mod_cast hb
    linarith
  have htE_ge1 : 1 ≤ t_E.walkDist := by
    have h1 := t_E.end_sub_start_le_walkDist
    rw [hsu_pos, hsb3_pos] at h1
    linarith [le_abs_self (7 / 6 - sa3.pos)]
  have htE_le1 : t_E.walkDist ≤ 1 := by linarith
  have htE_eq1 : t_E.walkDist = 1 := le_antisymm htE_le1 htE_ge1
  have hsa3_eq : sa3.pos = 1 / 6 := by
    have h1 := t_E.end_sub_start_le_walkDist
    rw [hsu_pos, hsb3_pos, htE_eq1] at h1
    linarith [le_abs_self (7 / 6 - sa3.pos)]
  have hsa0_eq : sa0.pos = 0 := by linarith [hv_sa0.1, hv_sa1.1, hv_sa2.1]
  have hsa1_eq : sa1.pos = 0 := by linarith [hv_sa0.1, hv_sa1.1, hv_sa2.1]
  have hsa2_eq : sa2.pos = 0 := by linarith [hv_sa0.1, hv_sa1.1, hv_sa2.1]
  have hrp_su : rightPotential_err su = 2 := by
    have hsuc : countGe 1 su.allBananas = 2 := by
      rw [hsu_all, countGe_add_err, countGe_single_err, countGe_single_err,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by norm_num)))]
    have hall_split : countGe 1 su.allBananas = su.back + countGe 1 su.stocks := by
      rw [CamelState.allBananas_def, countGe_add_err, countGe_single_err,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by rw [hsu_pos]; norm_num)))]
    have hnot : ¬ su.pos < 1 := by rw [hsu_pos]; norm_num
    rw [rightPotential_err, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]
    omega
  have hrp_sb3 := rightPotential_le_of_monotone_err hv_sb3 t_E heE
    (by rw [htE_eq1, hsu_pos, hsb3_pos, hsa3_eq]; norm_num)
  have hsb3_lt1 : sb3.pos < 1 := by rw [hsb3_pos, hsa3_eq]; norm_num
  have hcg_sb3 : 1 ≤ countGe 1 sb3.stocks := by
    rw [hrp_su, rightPotential_err,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsb3_lt1))] at hrp_sb3
    omega
  have hcg_sa3 : 1 ≤ countGe 1 sa3.stocks := by
    cases eat3 with
    | eatFromBack _ _ => simpa using hcg_sb3
    | eatFromStock _ hs =>
      dsimp only at hcg_sb3
      have hsplit : sa3.stocks =
          (sa3.stocks - Finsupp.single sa3.pos 1) + Finsupp.single sa3.pos 1 := by
        ext x; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        by_cases hx : x = sa3.pos <;> simp [hx, Nat.sub_add_cancel, hs]
      have hcg := congrArg (countGe 1) hsplit
      rw [countGe_add_err, countGe_single_err,
        ite_eq_right_iff.mpr (fun h ↦ by linarith [hsa3_eq])] at hcg
      omega
    | _ => simp at he_eat3
  have hex_hi : ∃ x ∈ sa3.stocks.support, 1 ≤ x := by
    by_contra hnone; push Not at hnone
    have h0 : countGe 1 sa3.stocks = 0 := by
      rw [countGe_def, Finsupp.sum]
      exact Finset.sum_eq_zero fun x hx ↦ by
        simp only [ite_eq_right_iff]
        intro h; linarith [hnone x hx]
    omega
  rcases hex_hi with ⟨x_hi, hx_hi_mem, hx_hi_ge1⟩
  let t_03 : CamelTrace 1 (initialState (13 / 2 : ℝ)) sa3 :=
    t_A.append (.cons eat0 (t_B.append (.cons eat1 (t_C.append (.cons eat2 t_D)))))
  have h03_max : 1 ≤ t_03.maxPos := by
    have hinit_sup : ∀ x ∈ (initialState (13 / 2 : ℝ)).stocks.support, x ≤ 0 := by
      intro x hx
      rw [initialState_stocks, initialState_thirteen_halves_floor] at hx
      have := Finsupp.support_single_subset hx
      simp only [Finset.mem_singleton] at this
      linarith
    have hbd := stock_le_max_maxPos_err t_03 0 hinit_sup x_hi hx_hi_mem
    exact le_trans hx_hi_ge1 (hbd.trans_eq (max_eq_right t_03.left_le_maxPos))
  dsimp only [t_03] at h03_max
  rw [CamelTrace.maxPos_append, CamelTrace.maxPos_cons, CamelTrace.maxPos_append,
    CamelTrace.maxPos_cons, CamelTrace.maxPos_append, CamelTrace.maxPos_cons] at h03_max
  have hmax_cases :
      1 ≤ t_A.maxPos ∨ 1 ≤ t_B.maxPos ∨ 1 ≤ t_C.maxPos ∨ 1 ≤ t_D.maxPos := by
    rcases le_max_iff.mp h03_max with h | h
    · exact Or.inl h
    · rcases le_max_iff.mp h with h | h
      · exact Or.inl (by linarith [h, hsa0_eq, t_A.right_le_maxPos])
      · rcases le_max_iff.mp h with h | h
        · exact Or.inr (Or.inl h)
        · rcases le_max_iff.mp h with h | h
          · exact Or.inr (Or.inl (by linarith [h, hsa1_eq, t_B.right_le_maxPos]))
          · rcases le_max_iff.mp h with h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · rcases le_max_iff.mp h with h | h
              · exact Or.inr (Or.inr (Or.inl (by linarith [h, hsa2_eq, t_C.right_le_maxPos])))
              · exact Or.inr (Or.inr (Or.inr h))
  rcases hmax_cases with hA | hB | hC | hD
  · have h1 := maxPos_le_start_add_walkDist_err t_A
    rw [initialState_thirteen_halves_pos, zero_add] at h1
    linarith [hv_sa0.2.1]
  · have h1 := walkDist_ge_of_le_maxPos_err t_B hB
    rw [hsb0_pos, hsa0_eq, hsa1_eq] at h1
    linarith [hv_sa1.2.1, t_A.walkDist_nonneg]
  · have h1 := walkDist_ge_of_le_maxPos_err t_C hC
    rw [hsb1_pos, hsa1_eq, hsa2_eq] at h1
    have hD_ge : 1 / 6 ≤ t_D.walkDist := by
      have := t_D.end_sub_start_le_walkDist
      rw [hsb2_pos, hsa2_eq, hsa3_eq] at this
      linarith [le_abs_self (1 / 6 - (0 : ℝ))]
    linarith [hsa1_st]
  · have h1 := walkDist_ge_of_le_maxPos_err t_D hD
    rw [hsb2_pos, hsa2_eq, hsa3_eq] at h1
    linarith [hsa2_st]

end Papers.arxiv_2404_02828
