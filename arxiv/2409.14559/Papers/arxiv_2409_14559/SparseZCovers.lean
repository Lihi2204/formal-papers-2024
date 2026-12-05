module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Radoszewski, Wiktor Zuba, "Computing
   String Covers in Sublinear Time", arXiv:2409.14559, https://arxiv.org/abs/2409.14559, DOI:
   https://doi.org/10.1007/978-3-031-72200-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14559.SparseZDLL
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import Mathlib.Tactic.Linarith

/-!
# Doubly-Linked List Sparse Z-Value Cover Collector (`arXiv:2409.14559`)

This module proves functional correctness (`dllCoversProg_spec`) for the `O(M + log n)` doubly-
linked list cover collector `dllCoversProg` defined and realized in
`Papers.arxiv_2409_14559.SparseZDLL`.

## Main results

* `Papers.arxiv_2409_14559.dllCoversProg_spec`: exact `APBufInv` correctness, admissibility, and
  `O(M)` memory-cost bound for `dllCoversProg`.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory

/-! ## Correctness Specification (`dllCoversProg_spec`) -/

/-- Exact specification of `dllCoversProg`: given `APBufInv T apBuf (logn + 1) lo s.mem`,
establishes `APBufInv T apBuf (logn + 1) n s'.mem` in `O(M)` memory operations. -/
theorem dllCoversProg_spec {T : List ℕ} {w pos Zval ord M n lo apBuf logn : ℕ} {s : Memory.State}
    (hn : n = T.length) (hM1 : 1 ≤ M) (hlo : lo ≤ n) (hlogn : logn = Nat.log 2 n)
    (hfrontPos : pos + M ≤ s.frontier) (hfrontZ : Zval + M ≤ s.frontier)
    (hfrontOrd : ord + M ≤ s.frontier) (hfrontBuf : apBuf + 3 * (logn + 1) ≤ s.frontier)
    (hdisj_buf_pos : apBuf + 3 * (logn + 1) ≤ pos ∨ pos + M ≤ apBuf)
    (hdisj_buf_Z : apBuf + 3 * (logn + 1) ≤ Zval ∨ Zval + M ≤ apBuf)
    (hdisj_buf_ord : apBuf + 3 * (logn + 1) ≤ ord ∨ ord + M ≤ apBuf)
    (hpos0 : s.mem pos = 0)
    (hpos_lt : ∀ i < M, s.mem (pos + i) < n)
    (hpos_mono : ∀ i j, i < j → j < M → s.mem (pos + i) < s.mem (pos + j))
    (hZ_eq : ∀ k < M, s.mem (Zval + k) = lcp T (T.drop (s.mem (pos + k))))
    (hcomplete : ∀ p < n, ∀ ℓ, lo < ℓ → ℓ ≤ n → ℓ ≤ lcp T (T.drop p) →
      ∃ k < M, s.mem (pos + k) = p)
    (hord_perm : (List.ofFn fun j : Fin M ↦ s.mem (ord + j.val)).Perm (List.range M))
    (hord_sorted : ∀ i j, i ≤ j → j < M →
      s.mem (Zval + s.mem (ord + i)) ≤ s.mem (Zval + s.mem (ord + j)))
    (hinv : APBufInv T apBuf (logn + 1) lo s.mem)
    (hfitF : Fits w (s.frontier + 2 * M + 4))
    (hfitN : Fits w (n + 1)) :
    let d := (((pos, Zval), (ord, M)), ((n, lo), (apBuf, logn)))
    let s' := (Memory.spec 0).clientState s (dllCoversProg d)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (dllCoversProg d)) ∧
    memoryCost (dllCoversProg d) s ≤ 20 * M + 5 ∧
    s'.frontier = s.frontier + 2 * M + 2 ∧
    (∀ a < s.frontier, (a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a) → s'.mem a = s.mem a) ∧
    APBufInv T apBuf (logn + 1) n s'.mem := by
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (hpos_lt 0 (by omega))
  have hord_lt := ordPerm_lt hord_perm
  have hord_surj := ordPerm_surj hord_perm
  have hZ_le : ∀ k < M, s.mem (Zval + k) ≤ n := fun k hk ↦ by
    rw [hZ_eq k hk, hn]; exact List.lcpLen_le_length_left _ _
  have hZ0 : s.mem Zval = n := by
    have h := hZ_eq 0 (by omega)
    have hself : lcp T T = T.length := by
      rw [lcp_eq_iff]; exact ⟨le_rfl, le_rfl, rfl, fun hX _ ↦ absurd hX (lt_irrefl _)⟩
    simp only [Nat.add_zero, hpos0, List.drop_zero, hself] at h
    exact h.trans hn.symm
  have hnode_strict : ∀ a b, a < b → b ≤ M →
      nodePos s.mem pos M n a < nodePos s.mem pos M n b :=
    fun _ _ hab hb ↦ nodePos_strictMono hpos_lt hpos_mono hab hb
  set prev := s.frontier
  set nxt := s.frontier + (M + 1)
  set s1 := (Memory.spec 0).clientState s (Memory.alloc (M + 1))
  set s2 := (Memory.spec 0).clientState s1 (Memory.alloc (M + 1))
  set s3 := (Memory.spec 0).clientState s2 (Memory.write (nxt + M) M)
  have hI0 := dllInit_spec (w := w) (pos := pos) (M := M) (n := n) (s := s) hM1 hfrontPos hfitF
  set s4 := (Memory.spec 0).clientState s3
    (iterate dllInitStep (((pos, n), (prev, nxt)), M) M (0, 0))
  set mg0 := ((Memory.spec 0).clientResult s3
    (iterate dllInitStep (((pos, n), (prev, nxt)), M) M (0, 0))).2
  have halive0 := aliveAt_zero hord_perm
  have halive_eq_ge : ∀ idx, idx < M →
      (∀ j < idx, s.mem (Zval + s.mem (ord + j)) < s.mem (Zval + s.mem (ord + idx))) →
      aliveAt s.mem ord M idx =
        ((Finset.range M).filter fun k ↦
          s.mem (Zval + s.mem (ord + idx)) ≤ s.mem (Zval + k)) ∪ {M} := by
    intro idx hidx hlt_prev
    ext x
    simp only [mem_aliveAt, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_range]
    constructor
    · rintro (rfl | rfl | ⟨j, hj1, hj2, rfl⟩)
      · left; exact ⟨by omega, by rw [Nat.add_zero, hZ0]; exact hZ_le _ (hord_lt idx hidx)⟩
      · right; rfl
      · left; exact ⟨hord_lt j hj2, hord_sorted idx j hj1 hj2⟩
    · rintro (⟨hxM, hxz⟩ | rfl)
      · obtain ⟨j, hjM, rfl⟩ := hord_surj x hxM
        by_cases hj : j < idx
        · exact absurd (hlt_prev j hj) (by omega)
        · exact Or.inr (Or.inr ⟨j, by omega, hjM, rfl⟩)
      · exact Or.inr (Or.inl rfl)
  set Ddel := ((((pos, Zval), (ord, M)), ((prev, nxt), (n, lo))), (apBuf, logn))
  have hdel : ∀ rem idx mg prevZ curK (sc : Memory.State),
      idx + rem ≤ M →
      sc.frontier = s.frontier + 2 * M + 2 →
      (∀ a < s.frontier, (a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a) → sc.mem a = s.mem a) →
      DLLInv sc.mem pos prev nxt M n mg (aliveAt s.mem ord M idx) →
      (idx = 0 → prevZ = 0) →
      (0 < idx → prevZ = s.mem (Zval + s.mem (ord + (idx - 1)))) →
      APBufInv T apBuf (logn + 1) (max lo prevZ) sc.mem →
      2 ^ curK ≤ max 1 (max lo prevZ) →
      curK ≤ logn →
      let p := iterate dllDeleteStep Ddel rem ((idx, (mg, prevZ)), (curK, 2 ^ curK))
      let sEnd := (Memory.spec 0).clientState sc p
      (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc p) ∧
      memoryCost p sc ≤ 14 * rem ∧
      sEnd.frontier = s.frontier + 2 * M + 2 ∧
      (∀ a < s.frontier, (a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a) → sEnd.mem a = s.mem a) ∧
      APBufInv T apBuf (logn + 1)
        (if idx + rem = 0 then lo
         else max lo (s.mem (Zval + s.mem (ord + (idx + rem - 1))))) sEnd.mem := by
    intro rem; induction rem with
    | zero =>
      intro idx mg prevZ curK sc _ hfr hpre _ hpz0 hpzpos hap _ _
      refine ⟨validHistory_pure w sc _, by simp [iterate, memoryCost_pure], hfr, hpre, ?_⟩
      rw [iterate, StateTransitionSpec.clientState_pure]
      by_cases h0 : idx = 0
      · subst h0; simpa [hpz0 rfl] using hap
      · simp only [Nat.add_zero, h0, ↓reduceIte, ← hpzpos (by omega)]; exact hap
    | succ rem ih =>
      intro idx mg prevZ curK sc hirem hfr hpre hdll hpz0 hpzpos hap hpowK hKlog
      have hidx : idx < M := by omega
      set k := s.mem (ord + idx)
      have hkM : k < M := hord_lt idx hidx
      set z := s.mem (Zval + k)
      have hz_le : z ≤ n := hZ_le k hkM
      have hread_ord : sc.mem (ord + idx) = k := hpre _ (by omega) (by omega)
      have hread_Z : sc.mem (Zval + k) = z := hpre _ (by omega) (by omega)
      have hprevZ_le : prevZ ≤ z := by
        by_cases h0 : idx = 0
        · rw [hpz0 h0]; exact Nat.zero_le _
        · rw [hpzpos (by omega)]; exact hord_sorted (idx - 1) idx (by omega) hidx
      have hprevZ'_eq : (if prevZ < z then z else prevZ) = z := by split_ifs <;> omega
      have hcov_iff : prevZ < z → lo < z → (mg ≤ z ↔ IsCover (T.take z) T) := by
        intro hpz_lt hlo_lt
        have hlt_prev : ∀ j < idx, s.mem (Zval + s.mem (ord + j)) < z := by
          intro j hj
          have h1 := hord_sorted j (idx - 1) (by omega) (by omega)
          have h2 := hpzpos (by omega)
          omega
        have hal := halive_eq_ge idx hidx hlt_prev
        have hnode_sc : ∀ u ≤ M, nodePos sc.mem pos M n u = nodePos s.mem pos M n u := fun u hu ↦
          nodePos_congr hu fun i hi ↦ hpre _ (by omega) (by omega)
        rw [isCover_iff_zMaxGap (by omega) (by omega)]
        constructor
        · intro hmg_le a b hab ⟨ha_lt, ha_z⟩ hb_sp hno
          obtain ⟨ka, hkaM, hka_eq⟩ := hcomplete a (by omega) z hlo_lt hz_le ha_z
          have hka_al : ka ∈ aliveAt s.mem ord M idx := by
            rw [hal]; exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hkaM, by rw [hZ_eq ka hkaM, hka_eq]; exact ha_z⟩)
          have hkb_ex : ∃ kb ∈ aliveAt s.mem ord M idx, nodePos s.mem pos M n kb = b := by
            rcases hb_sp with ⟨hb_lt, hb_z⟩ | rfl
            · obtain ⟨kb, hkbM, hkb_eq⟩ := hcomplete b (by omega) z hlo_lt hz_le hb_z
              exact ⟨kb, by rw [hal]; exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr hkbM, by rw [hZ_eq kb hkbM, hkb_eq]; exact hb_z⟩),
                by rw [nodePos_of_ne (by omega), hkb_eq]⟩
            · exact ⟨M, hdll.2.1, by rw [nodePos_sentinel, hn]⟩
          obtain ⟨kb, hkb_al, hkb_eq⟩ := hkb_ex
          have hka_pos : nodePos s.mem pos M n ka = a := by
            rw [nodePos_of_ne (by omega), hka_eq]
          have hka_lt_kb : ka < kb := by
            by_contra hge
            rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hgt
            · omega
            · have := hnode_strict kb ka hgt (hdll.2.2.1 ka hka_al); omega
          have hno_k : ∀ c ∈ aliveAt s.mem ord M idx, ka < c → kb ≤ c := by
            intro c hc hka_c
            by_contra hlt_c
            have hcM : c < M := lt_of_lt_of_le (Nat.lt_of_not_ge hlt_c) (hdll.2.2.1 kb hkb_al)
            have hc_pos_lt1 := hnode_strict ka c hka_c (by omega)
            have hc_pos_lt2 := hnode_strict c kb (Nat.lt_of_not_ge hlt_c) (hdll.2.2.1 kb hkb_al)
            rw [hal] at hc
            rcases Finset.mem_union.mp hc with h1 | h2
            · have hf := Finset.mem_filter.mp h1
              have hc_z : z ≤ lcp T (T.drop (s.mem (pos + c))) := by rw [← hZ_eq c hcM]; exact hf.2
              exact hno (s.mem (pos + c))
                (by rw [hka_pos, nodePos_of_ne (by omega)] at hc_pos_lt1; exact hc_pos_lt1)
                (by rw [hkb_eq, nodePos_of_ne (by omega)] at hc_pos_lt2; exact hc_pos_lt2)
                ⟨by have := hpos_lt c hcM; omega, hc_z⟩
            · rw [Finset.mem_singleton] at h2; omega
          have hgap := hdll.2.2.2.2.2.1 ka hka_al kb hkb_al hka_lt_kb hno_k
          rw [hnode_sc _ (hdll.2.2.1 kb hkb_al), hnode_sc _ (hdll.2.2.1 ka hka_al),
            hka_pos, hkb_eq] at hgap
          omega
        · intro hgap_all
          obtain ⟨ka, hka_al, kb, hkb_al, hka_lt, hno_k, hmg_eq⟩ := hdll.2.2.2.2.2.2
          have hkaM : ka < M := lt_of_lt_of_le hka_lt (hdll.2.2.1 kb hkb_al)
          have ha_lt : s.mem (pos + ka) < T.length := by rw [← hn]; exact hpos_lt ka hkaM
          have ha_z : z ≤ lcp T (T.drop (s.mem (pos + ka))) := by
            rw [hal] at hka_al
            rcases Finset.mem_union.mp hka_al with h1 | h2
            · rw [← hZ_eq ka hkaM]; exact (Finset.mem_filter.mp h1).2
            · rw [Finset.mem_singleton] at h2; omega
          have hb_sp : (nodePos s.mem pos M n kb < T.length ∧
              z ≤ lcp T (T.drop (nodePos s.mem pos M n kb))) ∨
              nodePos s.mem pos M n kb = T.length := by
            by_cases hkbM : kb = M
            · right; subst hkbM; rw [nodePos_sentinel, hn]
            · left
              have hkb_lt : kb < M := lt_of_le_of_ne (hdll.2.2.1 kb hkb_al) hkbM
              rw [nodePos_of_ne hkbM]
              refine ⟨by rw [← hn]; exact hpos_lt kb hkb_lt, ?_⟩
              rw [hal] at hkb_al
              rcases Finset.mem_union.mp hkb_al with h1 | h2
              · rw [← hZ_eq kb hkb_lt]; exact (Finset.mem_filter.mp h1).2
              · rw [Finset.mem_singleton] at h2; omega
          have hno_p : ∀ c, s.mem (pos + ka) < c → c < nodePos s.mem pos M n kb →
              ¬ (c < T.length ∧ z ≤ lcp T (T.drop c)) := by
            intro c hc1 hc2 ⟨hc_lt, hc_z⟩
            obtain ⟨kc, hkcM, hkc_eq⟩ := hcomplete c (by omega) z hlo_lt hz_le hc_z
            have hkc_al : kc ∈ aliveAt s.mem ord M idx := by
              rw [hal]; exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr hkcM, by rw [hZ_eq kc hkcM, hkc_eq]; exact hc_z⟩)
            have hka_kc : ka < kc := by
              by_contra hge
              rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hgt
              · omega
              · have := hpos_mono kc ka hgt hkaM; omega
            have hkb_le := hno_k kc hkc_al hka_kc
            have hle_nc : nodePos s.mem pos M n kb ≤ nodePos s.mem pos M n kc := by
              rcases eq_or_lt_of_le hkb_le with rfl | hgt
              · exact le_rfl
              · exact (hnode_strict kb kc hgt (by omega)).le
            have hkc_pos : nodePos s.mem pos M n kc = c := by
              rw [nodePos_of_ne (by omega), hkc_eq]
            rw [hkc_pos] at hle_nc
            omega
          have hle := hgap_all (s.mem (pos + ka)) (nodePos s.mem pos M n kb)
            (by have := hnode_strict ka kb hka_lt (hdll.2.2.1 kb hkb_al)
                rwa [nodePos_of_ne (by omega)] at this)
            ⟨ha_lt, ha_z⟩ hb_sp hno_p
          rw [← hmg_eq, hnode_sc _ (hdll.2.2.1 kb hkb_al), hnode_sc _ (hdll.2.2.1 ka hka_al),
            nodePos_of_ne (i := ka) (by omega)]
          exact hle
      have hno_between : ∀ ℓ, max lo prevZ < ℓ → ℓ < z → ¬ IsCover (T.take ℓ) T := by
        intro ℓ hℓ1 hℓ2 hcov
        have hcov_z : lcp T (T.drop (T.length - ℓ)) = ℓ :=
          cover_eq_lcp_drop_sub (by omega) (by omega) hcov
        obtain ⟨kℓ, hkℓM, hkℓ_eq⟩ := hcomplete (T.length - ℓ) (by omega) ℓ
          (by omega) (by omega) (by omega)
        obtain ⟨jℓ, hjℓM, hjℓ_eq⟩ := hord_surj kℓ hkℓM
        have hZ_jℓ : s.mem (Zval + s.mem (ord + jℓ)) = ℓ := by
          rw [hjℓ_eq, hZ_eq kℓ hkℓM, hkℓ_eq, hcov_z]
        by_cases hj : jℓ < idx
        · have h1 := hord_sorted jℓ (idx - 1) (by omega) (by omega)
          have h2 := hpzpos (by omega)
          omega
        · have h1 := hord_sorted idx jℓ (by omega) hjℓM
          have hz_def : z = s.mem (Zval + s.mem (ord + idx)) := rfl
          omega
      have hpos_disj : ∀ u < M, pos + u < apBuf ∨ apBuf + 3 * (logn + 1) ≤ pos + u := fun u hu ↦ by
        rcases hdisj_buf_pos with h1 | h2
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
      have hpos_front : ∀ u < M, pos + u < s.frontier := fun u hu ↦ by omega
      let insProg : Memory.Prog (ℕ × ℕ) :=
        dllInsertStep (((apBuf, logn), (lo, prevZ)), ((mg, z), (curK, 2 ^ curK)))
      have hins :
          let kp := (Memory.spec 0).clientResult sc insProg
          let sMid := (Memory.spec 0).clientState sc insProg
          (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc insProg) ∧
          memoryCost insProg sc ≤ 5 ∧
          sMid.frontier = s.frontier + 2 * M + 2 ∧
          (∀ a, a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a → sMid.mem a = sc.mem a) ∧
          APBufInv T apBuf (logn + 1) (max lo z) sMid.mem ∧
          kp.2 = 2 ^ kp.1 ∧ 2 ^ kp.1 ≤ max 1 (max lo z) ∧ kp.1 ≤ logn := by
        by_cases hcond : prevZ < z ∧ lo < z ∧ mg ≤ z
        · obtain ⟨h1', h2', h3'⟩ := hcond
          have hins_eq : insProg = (do
              let kp ← advanceBucketProg ((z, logn), (curK, 2 ^ curK))
              insertAPSlotProg ((apBuf, kp.1), z)
              pure kp) := dllInsertStep_eq_active h1' h2' h3'
          have hz_cov : IsCover (T.take z) T := (hcov_iff h1' h2').mp h3'
          have hlog_z : Nat.log 2 z ≤ logn := by rw [hlogn]; exact Nat.log_mono_right hz_le
          have hpow_z : 2 ^ curK ≤ z := by omega
          have hadv_res := clientResult_advanceBucketProg sc hpow_z hlog_z
          have hadv_st := clientState_advanceBucketProg sc hpow_z hlog_z
          have hadv_cost := memoryCost_advanceBucketProg sc hpow_z hlog_z
          set kz := Nat.log 2 z
          have hkz_lt : kz < logn + 1 := by omega
          have hslot_st := insertAPSlotProg_state_spec (apBuf := apBuf) (k := kz) (ℓ := z) (s := sc)
          have hcur_kz := hap kz hkz_lt
          have hadd_eq : (ArithProg.mk z 0 1).toFinset =
              (coverLengths T).filter
                (fun ℓ ↦ 2 ^ kz ≤ ℓ ∧ ℓ < 2 ^ (kz + 1) ∧ max lo prevZ < ℓ ∧ ℓ ≤ max lo z) := by
            ext x
            rw [ArithProg.toFinset_eq_singleton_of_count_one rfl]
            simp only [Finset.mem_singleton, Finset.mem_filter, mem_coverLengths]
            constructor
            · rintro rfl
              exact ⟨⟨by omega, by omega, hz_cov⟩, Nat.pow_log_le_self 2 (by omega),
                Nat.lt_pow_succ_log_self (by decide) z, by omega, by omega⟩
            · rintro ⟨⟨hx1, hxT, hxcov⟩, _, _, hxlo, hxhi⟩
              by_contra hne
              exact hno_between x hxlo (by omega) hxcov
          have hmerged := merge_canonical_ap_slice (show max lo prevZ ≤ max lo z by omega)
            hcur_kz.1 hcur_kz.2 hadd_eq (isCanonicalAP_singleton z)
          have hcur_cnt_le : (readAPSlot sc.mem apBuf kz).count ≤ n := by
            have hsub : (readAPSlot sc.mem apBuf kz).toFinset ⊆ Finset.Icc 1 n := by
              rw [hcur_kz.1]; intro x hx; rw [Finset.mem_filter] at hx
              have := mem_coverLengths.mp hx.1; rw [Finset.mem_Icc]; omega
            by_cases hc2 : 2 ≤ (readAPSlot sc.mem apBuf kz).count
            · have := ArithProg.card_toFinset (hcur_kz.2.2.2 hc2)
              have hle := Finset.card_le_card hsub; simp at hle; omega
            · omega
          dsimp only; rw [hins_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · refine validHistory_bind_step (validHistory_advanceBucketProg w _ sc) ?_
            rw [hadv_st, hadv_res]
            refine validHistory_bind_step (validHistory_insertAPSlotProg (by omega)
              (hfitN.of_le (by omega)) (hfitN.of_le (Nat.add_le_add_right hcur_cnt_le 1))) ?_
            exact validHistory_pure w _ _
          · rw [memoryCost_bind', hadv_cost, hadv_st, hadv_res, memoryCost_bind', memoryCost_pure,
              Nat.zero_add, Nat.add_zero]
            exact memoryCost_insertAPSlotProg_le _ _
          · rw [StateTransitionSpec.clientState_bind, hadv_st, hadv_res,
              StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
            exact hslot_st.1.trans hfr
          · intro a ha
            rw [StateTransitionSpec.clientState_bind, hadv_st, hadv_res,
              StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
            exact hslot_st.2.1 a (by omega)
          · intro j hj
            rw [StateTransitionSpec.clientState_bind, hadv_st, hadv_res,
              StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
            by_cases hjk : j = kz
            · subst j; rw [hslot_st.2.2]; exact hmerged
            · have heq_j : readAPSlot ((Memory.spec 0).clientState sc
                  (insertAPSlotProg ((apBuf, kz), z))).mem apBuf j =
                  readAPSlot sc.mem apBuf j :=
                readAPSlot_congr (hslot_st.2.1 _ (by omega)) (hslot_st.2.1 _ (by omega))
                  (hslot_st.2.1 _ (by omega))
              rw [heq_j]
              refine ⟨?_, (hap j hj).2⟩
              rw [(hap j hj).1]
              ext x; simp only [Finset.mem_filter, mem_coverLengths]
              constructor
              · rintro ⟨hx, h1'', h2'', h3''⟩; exact ⟨hx, h1'', h2'', by omega⟩
              · rintro ⟨hx, h1'', h2'', h3''⟩
                refine ⟨hx, h1'', h2'', ?_⟩
                by_contra hgt
                by_cases hxz : x = z
                · subst hxz
                  have hj_eq : j = kz := by
                    have hlog1 := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr h1''
                    have hlog2 := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr h2''
                    omega
                  exact hjk hj_eq
                · exact hno_between x (by omega) (by omega) hx.2.2
          · rw [StateTransitionSpec.clientResult_bind, hadv_st, hadv_res,
              StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
          · rw [StateTransitionSpec.clientResult_bind, hadv_st, hadv_res,
              StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
            dsimp only; have hkz_le : 2 ^ kz ≤ z := Nat.pow_log_le_self 2 (by omega); omega
          · rw [StateTransitionSpec.clientResult_bind, hadv_st, hadv_res,
              StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
            exact hlog_z
        · have hnoop : insProg = pure (curK, 2 ^ curK) := dllInsertStep_eq_pure hcond
          dsimp only; rw [hnoop, StateTransitionSpec.clientState_pure,
            StateTransitionSpec.clientResult_pure]
          refine ⟨validHistory_pure w _ _, by simp [memoryCost_pure], hfr, fun _ _ ↦ rfl, ?_, rfl,
            by dsimp only; omega, hKlog⟩
          intro j hj
          refine ⟨?_, (hap j hj).2⟩
          rw [(hap j hj).1]
          ext x; simp only [Finset.mem_filter, mem_coverLengths]
          constructor
          · rintro ⟨hx, h1'', h2'', h3''⟩; exact ⟨hx, h1'', h2'', by omega⟩
          · rintro ⟨hx, h1'', h2'', h3''⟩
            refine ⟨hx, h1'', h2'', ?_⟩
            by_contra hgt
            by_cases hxz : x = z
            · subst hxz
              exact hcond ⟨by omega, by omega, (hcov_iff (by omega) (by omega)).mpr hx.2.2⟩
            · exact hno_between x (by omega) (by omega) hx.2.2
      set sMid := (Memory.spec 0).clientState sc insProg
      set kp := (Memory.spec 0).clientResult sc insProg
      have hpres_mid : ∀ a, a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a → sMid.mem a = sc.mem a :=
        hins.2.2.2.1
      have hdll_mid : DLLInv sMid.mem pos prev nxt M n mg (aliveAt s.mem ord M idx) :=
        dllInv_congr (fun u _ ↦ hpres_mid _ (Or.inr (by omega)))
          (fun u _ ↦ hpres_mid _ (Or.inr (by omega)))
          (fun u hu ↦ hpres_mid _ (by
            rcases hdisj_buf_pos with h1 | h2 <;> [right; left] <;> omega))
          hdll
      have halive_succ := aliveAt_succ hord_perm hidx
      have hnode_mid : ∀ a b, a < b → b ≤ M →
          nodePos sMid.mem pos M n a < nodePos sMid.mem pos M n b := by
        intro a b hab hb
        have hpos_eq : ∀ u < M, sMid.mem (pos + u) = s.mem (pos + u) := fun u hu ↦
          (hpres_mid _ (hpos_disj u hu)).trans (hpre _ (hpos_front u hu) (hpos_disj u hu))
        rw [nodePos_congr (le_trans (le_of_lt hab) hb) hpos_eq, nodePos_congr hb hpos_eq]
        exact hnode_strict a b hab hb
      have hdel_sub := dllUnlink_spec (w := w) (pos := pos) (prev := prev) (nxt := nxt)
        (M := M) (n := n) (k := k) (mg := mg) (front0 := s.frontier)
        (alive := aliveAt s.mem ord M idx) (sMid := sMid) rfl rfl hfrontPos hins.2.2.1 hkM
        (fun _ ↦ mem_aliveAt.mpr (Or.inr (Or.inr ⟨idx, le_rfl, hidx, rfl⟩)))
        hnode_mid hdll_mid hfitF
      let delProg : Memory.Prog ℕ :=
        dllUnlinkStep (((pos, n), (prev, nxt)), ((M, k), mg))
      have hdel_cost : memoryCost delProg sMid ≤ 6 := hdel_sub.2.1
      set sNext := (Memory.spec 0).clientState sMid delProg
      set mgNext := (Memory.spec 0).clientResult sMid delProg
      have hev := dllDeleteStep_eval (w := w) (pos := pos) (Zval := Zval) (ord := ord) (M := M)
        (prev := prev) (nxt := nxt) (n := n) (lo := lo) (apBuf := apBuf) (logn := logn)
        (idx := idx) (mg := mg) (prevZ := prevZ) (curK := curK) (curPow2 := 2 ^ curK) (sc := sc)
        (by omega) (by rw [hread_ord]; omega)
      dsimp only at hev
      rw [hread_ord, hread_Z] at hev
      have hstep_res : (Memory.spec 0).clientResult sc
          (dllDeleteStep (Ddel, ((idx, (mg, prevZ)), (curK, 2 ^ curK)))) =
          ((idx + 1, (mgNext, z)), (kp.1, 2 ^ kp.1)) := by
        rw [hev.1, hprevZ'_eq]; congr 1; exact Prod.ext rfl hins.2.2.2.2.2.1
      have hstep_st : (Memory.spec 0).clientState sc
          (dllDeleteStep (Ddel, ((idx, (mg, prevZ)), (curK, 2 ^ curK)))) = sNext := hev.2.1
      have hstep_hv : (Memory.spec w).ValidHistory sc
          ((Memory.spec w).clientHistory sc
            (dllDeleteStep (Ddel, ((idx, (mg, prevZ)), (curK, 2 ^ curK))))) :=
        hev.2.2.2 hins.1 hdel_sub.1
      have hstep_cost : memoryCost
          (dllDeleteStep (Ddel, ((idx, (mg, prevZ)), (curK, 2 ^ curK)))) sc ≤ 14 := by
        rw [hev.2.2.1]; have c1 := hins.2.1
        dsimp only [insProg, delProg, sMid] at c1 hdel_cost; omega
      have ih' := ih (idx + 1) mgNext z kp.1 sNext (by omega) (hdel_sub.2.2.1.trans hins.2.2.1)
        (fun a ha1 ha2 ↦
          (hdel_sub.2.2.2.1 a ha1).trans ((hins.2.2.2.1 a ha2).trans (hpre a ha1 ha2)))
        (by rw [halive_succ]; exact hdel_sub.2.2.2.2) (fun h ↦ by omega) (fun _ ↦ by simp [z, k])
        (fun j hj ↦ by
          have hdel_pres : ∀ a < s.frontier, sNext.mem a = sMid.mem a := hdel_sub.2.2.2.1
          rw [readAPSlot_congr (hdel_pres _ (by omega)) (hdel_pres _ (by omega))
            (hdel_pres _ (by omega))]
          exact hins.2.2.2.2.1 j hj)
        hins.2.2.2.2.2.2.1 hins.2.2.2.2.2.2.2
      rw [show iterate dllDeleteStep Ddel (rem + 1) ((idx, (mg, prevZ)), (curK, 2 ^ curK)) =
            dllDeleteStep (Ddel, ((idx, (mg, prevZ)), (curK, 2 ^ curK))) >>=
              iterate dllDeleteStep Ddel rem from rfl]
      refine ⟨validHistory_bind_step hstep_hv (by rw [hstep_st, hstep_res]; exact ih'.1),
        by rw [memoryCost_bind', hstep_st, hstep_res]; have := ih'.2.1; omega,
        by rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]; exact ih'.2.2.1,
        fun a ha1 ha2 ↦ by
          rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]
          exact ih'.2.2.2.1 a ha1 ha2,
        ?_⟩
      rw [StateTransitionSpec.clientState_bind, hstep_st, hstep_res]
      simpa only [show idx + 1 + rem = idx + (rem + 1) by omega] using ih'.2.2.2.2
  have hD := hdel M 0 mg0 0 0 s4 (by omega) hI0.2.2.1 (fun a ha _ ↦ hI0.2.2.2.1 a ha)
    (by rw [halive0]; exact hI0.2.2.2.2) (fun _ ↦ rfl) (fun h ↦ by omega)
    (fun j hj ↦ by
      rw [readAPSlot_congr (hI0.2.2.2.1 _ (by omega)) (hI0.2.2.2.1 _ (by omega))
        (hI0.2.2.2.1 _ (by omega))]
      simpa using hinv j hj)
    (by omega) (Nat.zero_le _)
  have hlast_Z : s.mem (Zval + s.mem (ord + (M - 1))) = n := by
    obtain ⟨j0, hj0M, hj0_eq⟩ := hord_surj 0 (by omega)
    have h1 := hord_sorted j0 (M - 1) (by omega) (by omega)
    rw [hj0_eq, Nat.add_zero, hZ0] at h1
    have h2 := hZ_le _ (hord_lt (M - 1) (by omega))
    omega
  have hevC := dllCoversProg_eval (w := w) (pos := pos) (Zval := Zval) (ord := ord) (M := M)
    (n := n) (lo := lo) (apBuf := apBuf) (logn := logn) (s := s) hfitF
  dsimp only at hevC ⊢
  refine ⟨hevC.2.2 hI0.1 hD.1, ?_, ?_, ?_, ?_⟩
  · rw [hevC.2.1]; have cI := hI0.2.1; have cD := hD.2.1
    simp only [Nat.pow_zero] at cD
    dsimp only [Ddel, mg0, s4, s3, s2, s1, prev, nxt] at cI cD; omega
  · rw [hevC.1]; exact hD.2.2.1
  · intro a ha1 ha2; rw [hevC.1]; exact hD.2.2.2.1 a ha1 ha2
  · rw [hevC.1]
    have hfin := hD.2.2.2.2
    simp only [Nat.zero_add, show M ≠ 0 by omega, ↓reduceIte, hlast_Z,
      Nat.max_eq_right hlo] at hfin
    exact hfin

end Papers.arxiv_2409_14559

end
