module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpitha P. Bharathi, Monaldo Mastrolilli,
   "Ideal Membership Problem for Boolean Minority and Dual Discriminator", arXiv:2410.22102,
   https://arxiv.org/abs/2410.22102, DOI: https://doi.org/10.1137/23m1556010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22102.DualDiscriminatorCertPoly1

/-!
# Dual Discriminator: Polynomial-Time Complexity of the Certificate Finder (Part 2)

This module proves that Stage 2 (`reduceOneLevel` iterated over degrees `d, d - 1, …, 0`),
`dualDiscProveRaw`, and `dualDiscProveMembership` run in multi-tape Turing machine polynomial time
(`ComputableInPolyTime`) for every fixed finite domain `D : Finset ℚ`, language `Γ : Language D`,
and degree bound `d : ℕ`.

## Main results

* `Papers.arxiv_2410_22102.reduceTermAllCPC_bounded` /
  `Papers.arxiv_2410_22102.buildQuadG_tail_bounds`: constant-factor common-denominator and `L¹`
  growth bounds across Substage 2a and Substage 2b.
* `Papers.arxiv_2410_22102.polytime_dualDiscProveMembership`: `dualDiscProveRaw` and
  `dualDiscProveMembership` are `ComputableInPolyTime`.
-/

public section

namespace Papers.arxiv_2410_22102

open MvPolynomial PaperLib PaperLib.MonomialOrder PaperLib.Polymorphism
open Cslib.Complexity Turing.MultiTapeTM

section CertPolyStage2

private theorem getLastD_eq_getLast_of_ne_nil {α : Type*} {l : List α} {d : α} (hl : l ≠ []) :
    l.getLastD d = l.getLast hl := by
  cases l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton _ _ _ => simp

private theorem size_le_self (a : ℕ) : a.size ≤ a :=
  Nat.size_le.2 Nat.lt_two_pow_self

/-- `rawToMvPoly n` is injective on canonical `RawPoly.WF n` sparse polynomials. -/
theorem rawToMvPoly_injective {n : ℕ} {p₁ p₂ : RawPoly}
    (h₁ : RawPoly.WF n p₁) (h₂ : RawPoly.WF n p₂)
    (heq : rawToMvPoly n p₁ = rawToMvPoly n p₂) : p₁ = p₂ := by
  rw [← mvPolyToRaw_rawToMvPoly h₁, ← mvPolyToRaw_rawToMvPoly h₂, heq]

/-- Substage 2a (`reduceTermAllCPC`) multiplies the common denominator by at most `Δ_C ^ d` and the
`L¹` bound by at most `(L_C * M_C) ^ d`. -/
theorem reduceTermAllCPC_bounded (D : Finset ℚ) (d : ℕ) {Δ_C M_C L_C : ℕ}
    (hΔC : 1 ≤ Δ_C) (hMC : 1 ≤ M_C) (hLC : 1 ≤ L_C)
    (hdiv_wf : ∀ (r : ℕ) (idxPts : List (List ℕ)) (μ : RawMonom), RawMonom.WF r μ →
      RawPoly.WF r (cpcLocalDivLookup D d ((r, idxPts), μ)).1 ∧
      ∀ u ∈ (cpcLocalDivLookup D d ((r, idxPts), μ)).1, u.1.length ≤ μ.length)
    (hdiv_bnd : ∀ inp,
      (cpcLocalDivLookup D d inp).1.length ≤ L_C ∧ (cpcLocalDivLookup D d inp).2.length ≤ L_C ∧
      (∀ t ∈ (cpcLocalDivLookup D d inp).1, t.2.den ∣ Δ_C ∧ t.2.num.natAbs ≤ M_C) ∧
      (∀ s ∈ (cpcLocalDivLookup D d inp).2, s.1.2.den ∣ Δ_C ∧ s.1.2.num.natAbs ≤ M_C ∧
        s.2.length ≤ L_C ∧ ∀ t ∈ s.2, t.2.den ∣ Δ_C ∧ t.2.num.natAbs ≤ M_C))
    (n' : ℕ) (net' : RawNet) {N deg Δ M : ℕ} (hΔ : 1 ≤ Δ) (hnN : n' ≤ N) (hdeg : deg ≤ d)
    (t : RawTerm) (htw : RawMonom.WF N t.1) (htnz : t.2 ≠ 0) (htl : t.1.length = deg)
    (htd : t.2.den ∣ Δ) (hta : |t.2| ≤ (M : ℚ)) :
    RawPolyBounded N d (Δ * Δ_C ^ d) ((M * (L_C * M_C) ^ d : ℕ) : ℚ)
      (reduceTermAllCPC D d (buildCPCBlks n' D.card net') t).1 := by
  set cpcBlks := buildCPCBlks n' D.card net'
  have hblk_Y : ∀ blk ∈ cpcBlks, blk.1.Pairwise (· < ·) ∧ ∀ y ∈ blk.1, y < N := by
    intro blk hblk; obtain ⟨xi, _, rfl⟩ := List.mem_map.1 hblk
    exact ⟨List.pairwise_lt_range.filter _,
      fun y hy ↦ (List.mem_range.1 (List.mem_filter.1 hy).1).trans_le hnN⟩
  have hone_wf : ∀ blk ∈ cpcBlks, ∀ {Δ' : ℕ} {S' : ℚ}, 1 ≤ Δ' →
      ∀ p : RawPoly, RawPolyBounded N d Δ' S' p →
      RawPolyBounded N d (Δ' * Δ_C) (S' * (L_C * M_C : ℕ))
        (((p.map (reduceTermOneCPC D d blk)).map Prod.fst).foldl rawPolyAdd []) := by
    intro blk hblk Δ' S' hΔ' p ⟨hpw, hpb, hps⟩
    obtain ⟨hYs, hYN⟩ := hblk_Y blk hblk
    have hget : ∀ (k : ℕ) (hk : k < blk.1.length), blk.1.getD k 0 = blk.1[k] := fun k hk ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have hterm : ∀ s ∈ p, RawPolyBounded N d (Δ' * Δ_C) (|s.2| * (L_C * M_C : ℕ))
        (reduceTermOneCPC D d blk s).1 := fun s hs ↦ by
      obtain ⟨hsw, hsnz⟩ := hpw.1 s hs
      obtain ⟨hsl, hsd⟩ := hpb s hs
      rw [reduceTermOneCPC_eq_ite]
      dsimp only
      set loc := (splitMonomOnY blk.1 s.1).1; set out := (splitMonomOnY blk.1 s.1).2
      have hout_wf : RawMonom.WF N out :=
        ⟨hsw.1.filter _, fun v hv ↦ hsw.2 v (List.mem_filter.1 hv).1⟩
      have hloc_out_len : loc.length + out.length = s.1.length := by
        have haux : ∀ ls : RawMonom,
            (ls.filterMap fun v ↦
              (List.range blk.1.length).find? fun i ↦ blk.1.getD i 0 == v).length +
            (ls.filter fun v ↦ !(blk.1.any fun y ↦ y == v)).length = ls.length := by
          intro ls; induction ls with
          | nil => rfl
          | cons v vs ih =>
            by_cases hv : v ∈ blk.1
            · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
              have hany : (blk.1.any fun y ↦ y == blk.1[i]) = true :=
                List.any_eq_true.2 ⟨blk.1[i], hv, by simp⟩
              cases hf : (List.range blk.1.length).find? (fun k ↦ blk.1.getD k 0 == blk.1[i]) with
              | some a =>
                simp only [List.filterMap_cons, hf, List.filter_cons, hany, Bool.not_true,
                  Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
              | none =>
                have hno := List.find?_eq_none.1 hf i (List.mem_range.2 hi)
                rw [hget i hi] at hno; simp at hno
            · have hany : (blk.1.any fun y ↦ y == v) = false := Bool.eq_false_iff.2 fun h ↦ by
                obtain ⟨y, hy, he⟩ := List.any_eq_true.1 h; exact hv ((beq_iff_eq.1 he) ▸ hy)
              have hnone : ((List.range blk.1.length).find?
                  fun k ↦ blk.1.getD k 0 == v) = none :=
                List.find?_eq_none.2 fun k hk h ↦ hv (by
                  have hk' := List.mem_range.1 hk
                  rw [hget k hk', beq_iff_eq] at h
                  exact h ▸ List.getElem_mem hk')
              simp only [List.filterMap_cons, hnone, List.filter_cons, hany, Bool.not_false,
                ↓reduceIte, List.length_cons]; omega
        exact haux s.1
      split_ifs with hemp
      · have h1_le : (1 : ℚ) ≤ (L_C * M_C : ℕ) := by exact_mod_cast Nat.mul_pos hLC hMC
        refine ⟨⟨fun u hu ↦ by rw [List.mem_singleton.1 hu]; exact ⟨hsw, hsnz⟩,
            List.pairwise_singleton _ _⟩,
          fun u hu ↦ ?_, ?_⟩
        · rw [List.mem_singleton.1 hu]
          exact ⟨hsl, hsd.trans (Nat.dvd_mul_right Δ' Δ_C)⟩
        · rw [List.map_singleton, List.sum_singleton]
          exact le_mul_of_one_le_right (abs_nonneg _) h1_le
      · have hloc_wf : RawMonom.WF blk.1.length loc := by
          refine ⟨?_, fun i hi ↦ by
            obtain ⟨_, _, hf⟩ := List.mem_filterMap.1 hi
            exact List.mem_range.1 (List.mem_of_find?_eq_some hf)⟩
          have hloc_pw : ∀ ls : RawMonom, ls.Pairwise (· ≤ ·) →
              (ls.filterMap fun v ↦
                (List.range blk.1.length).find? fun i ↦ blk.1.getD i 0 == v).Pairwise (· ≤ ·) := by
            intro ls; induction ls with
            | nil => intro _; exact .nil
            | cons v vs ih =>
              intro hp
              obtain ⟨hv, hvs⟩ := List.pairwise_cons.1 hp
              rw [List.filterMap_cons]
              cases hfv : (List.range blk.1.length).find? (fun i ↦ blk.1.getD i 0 == v) with
              | none => exact ih hvs
              | some i =>
                have hi := List.mem_range.1 (List.mem_of_find?_eq_some hfv)
                have hvi : blk.1[i] = v := by
                  have h1 := List.find?_some hfv; rwa [hget i hi, beq_iff_eq] at h1
                refine List.pairwise_cons.2 ⟨fun j hj ↦ ?_, ih hvs⟩
                obtain ⟨w, hw, hfw⟩ := List.mem_filterMap.1 hj
                have hj' := List.mem_range.1 (List.mem_of_find?_eq_some hfw)
                have hwj : blk.1[j] = w := by
                  have h2 := List.find?_some hfw; rwa [hget j hj', beq_iff_eq] at h2
                by_contra hgt
                exact not_lt_of_ge (hvi.trans_le ((hv w hw).trans_eq hwj.symm))
                  (List.pairwise_iff_getElem.1 hYs j i hj' hi (lt_of_not_ge hgt))
          exact hloc_pw s.1 hsw.1
        set res := cpcLocalDivLookup D d ((blk.1.length, blk.2), loc)
        obtain ⟨hrl, _, hrt, _⟩ := hdiv_bnd ((blk.1.length, blk.2), loc)
        obtain ⟨hres_w, hres_l⟩ := hdiv_wf blk.1.length blk.2 loc hloc_wf
        obtain ⟨hemb_m, _, hemb_p⟩ := embedRawPoly_spec hYs hYN
        have hemb_b : RawPolyBounded N loc.length Δ_C (L_C * M_C : ℕ)
            (embedRawPoly blk.1 res.1) := by
          refine ⟨(hemb_p _ hres_w).1, fun u hu ↦ ?_, ?_⟩
          · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
            exact ⟨by rw [(hemb_m w.1 (hres_w.1 w hw).1).2.1]; exact hres_l w hw, (hrt w hw).1⟩
          · have hle_each : ∀ u ∈ res.1, |u.2| ≤ (M_C : ℚ) := fun u hu ↦ by
              calc |u.2| = (u.2.num.natAbs : ℚ) / (u.2.den : ℚ) := by
                    conv_lhs => rw [← u.2.num_div_den]
                    rw [abs_div, Nat.abs_cast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
                _ ≤ (u.2.num.natAbs : ℚ) :=
                    div_le_self (Nat.cast_nonneg _) (by exact_mod_cast u.2.den_pos)
                _ ≤ (M_C : ℚ) := by exact_mod_cast (hrt u hu).2
            have hsum_le : ∀ ls : RawPoly, (∀ u ∈ ls, |u.2| ≤ (M_C : ℚ)) →
                (ls.map fun u ↦ |u.2|).sum ≤ (ls.length : ℚ) * (M_C : ℚ) := by
              intro ls; induction ls with
              | nil => simp
              | cons u us ih =>
                intro hall; simp only [List.map_cons, List.sum_cons, List.length_cons]
                have := hall u List.mem_cons_self
                have := ih fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
                push_cast; linarith
            simp only [embedRawPoly_eq_map, List.map_map, Function.comp_def]
            have hrlq : (res.1.length : ℚ) ≤ (L_C : ℚ) := by exact_mod_cast hrl
            have hprod : (res.1.length : ℚ) * (M_C : ℚ) ≤ ((L_C * M_C : ℕ) : ℚ) := by
              rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right hrlq (Nat.cast_nonneg _)
            exact (hsum_le res.1 hle_each).trans hprod
        have hmb := rawPolyMonomMul_bounded (d₁ := out.length) (Δ₁ := Δ') (K := |s.2|)
          (abs_nonneg _) hsd le_rfl hout_wf le_rfl hemb_b
        exact ⟨hmb.1, fun u hu ↦ ⟨(hmb.2.1 u hu).1.trans (by omega), (hmb.2.1 u hu).2⟩, hmb.2.2⟩
    have hfold_s : ∀ ls : RawPoly, (∀ s ∈ ls, s ∈ p) →
        RawPolyBounded N d (Δ' * Δ_C) ((ls.map fun s ↦ |s.2|).sum * (L_C * M_C : ℕ))
          (((ls.map (reduceTermOneCPC D d blk)).map Prod.fst).foldl rawPolyAdd []) := by
      intro ls; induction ls using List.reverseRecOn with
      | nil => exact fun _ ↦ ⟨⟨by simp, .nil⟩, by simp, by simp⟩
      | append_singleton rs s ih =>
        intro hls; simp only [List.map_append, List.foldl_append, List.map_singleton,
          List.foldl_cons, List.foldl_nil, List.sum_append, List.sum_singleton]
        have h3 := rawPolyAdd_bounded (Nat.mul_pos hΔ' hΔC)
          (ih fun u hu ↦ hls u (List.mem_append_left _ hu)) (hterm s (hls s (by simp)))
        exact ⟨h3.1, h3.2.1, h3.2.2.trans_eq (by ring)⟩
    have hr := hfold_s p fun _ h ↦ h
    exact ⟨hr.1, hr.2.1, hr.2.2.trans (mul_le_mul_of_nonneg_right hps (by positivity))⟩
  rw [reduceTermAllCPC_eq_foldl]
  dsimp only
  set touched := (cpcBlks.filter fun blk ↦ t.1.any fun v ↦ blk.1.any fun y ↦ y == v).take d
  have htch_len : touched.length ≤ d := List.length_take_le _ _
  have htch_sub : ∀ blk ∈ touched, blk ∈ cpcBlks := fun blk h ↦
    (List.mem_filter.1 (List.mem_of_mem_take h)).1
  have hbase : RawPolyBounded N d Δ (M : ℚ) [t] :=
    ⟨⟨fun u hu ↦ by rw [List.mem_singleton.1 hu]; exact ⟨htw, htnz⟩,
        List.pairwise_singleton _ _⟩,
      fun u hu ↦ by rw [List.mem_singleton.1 hu]; exact ⟨htl.trans_le hdeg, htd⟩,
      by rw [List.map_singleton, List.sum_singleton]; exact hta⟩
  have hfold_t : ∀ ls : List (List ℕ × List (List ℕ)), (∀ blk ∈ ls, blk ∈ cpcBlks) →
      RawPolyBounded N d (Δ * Δ_C ^ ls.length) ((M * (L_C * M_C) ^ ls.length : ℕ) : ℚ)
        (ls.foldl (fun (st : RawPoly × RawCert) blk ↦
          let mp := st.1.map (reduceTermOneCPC D d blk)
          ((mp.map Prod.fst).foldl rawPolyAdd [], st.2 ++ (mp.map Prod.snd).flatten))
          ([t], [])).1 := by
    intro ls; induction ls using List.reverseRecOn with
    | nil => intro _; simpa using hbase
    | append_singleton rs blk ih =>
      intro hls; simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.length_append, List.length_singleton]
      have h2 := hone_wf blk (hls blk (by simp)) (Nat.mul_pos hΔ (Nat.pow_pos hΔC)) _
        (ih fun b hb ↦ hls b (List.mem_append_left _ hb))
      have hde : Δ * Δ_C ^ rs.length * Δ_C = Δ * Δ_C ^ (rs.length + 1) := by rw [pow_succ]; ring
      have hme : ((M * (L_C * M_C) ^ rs.length : ℕ) : ℚ) * (L_C * M_C : ℕ) =
          ((M * (L_C * M_C) ^ (rs.length + 1) : ℕ) : ℚ) := by
        rw [pow_succ (L_C * M_C) rs.length]; push_cast; ring
      rw [hde, hme] at h2; exact h2
  obtain ⟨hw, hb, hs⟩ := hfold_t touched htch_sub
  exact ⟨hw,
    fun u hu ↦ ⟨(hb u hu).1,
      (hb u hu).2.trans (Nat.mul_dvd_mul_left Δ (Nat.pow_dvd_pow Δ_C htch_len))⟩,
    hs.trans (Nat.cast_le.2 (Nat.mul_le_mul_left M
      (Nat.pow_le_pow_right (Nat.mul_pos hLC hMC) htch_len)))⟩

/-- Tail denominator and `L¹` bounds on every quadratic generator `g ∈ buildQuadG`. -/
theorem buildQuadG_tail_bounds (D : Finset ℚ) {Δ_D K_D : ℕ}
    (hΔD : 1 ≤ Δ_D) (hKD : 2 ≤ K_D)
    (hdl_rat : ∀ i : ℕ, ((domList D).getD i 0).den ∣ Δ_D ∧ |(domList D).getD i 0| ≤ (K_D : ℚ))
    (n' : ℕ) (net' : RawNet) {N : ℕ} (hnN : n' ≤ N)
    (g : RawPoly) (hg : g ∈ buildQuadG (domList D) n' D.card net') :
    RawMonom.WF N (g.headD ([], 0)).1 ∧ (g.headD ([], 0)).1.length = 2 ∧
    RawPolyBounded N 1 (Δ_D * Δ_D) ((4 * K_D * K_D : ℕ) : ℚ) g.tail := by
  set m := D.card; set dl := domList D
  have hs2_N : ∀ e ∈ size2RawClasses n' m net', e.getLastD 0 < N := fun e he ↦ by
    rcases Nat.eq_zero_or_pos n' with rfl | hpos
    · simp [size2RawClasses_zero] at he
    · set act := (List.range n').filter fun p ↦
        let sz := (netDomIndices n' m net' p).length; decide (2 ≤ sz ∧ (2 = 0 ∨ sz ≤ 2))
      have hsub : ∀ (ls : List ℕ) (c : List ℕ),
          c ∈ ls.foldl (fun cls p ↦ if cls.any (fun c ↦ decide (p ∈ c)) then cls
            else cls ++ [act.filter fun q ↦ netIsPerm n' m net' p q]) [] → ∀ q ∈ c, q < n' := by
        intro ls; induction ls using List.reverseRecOn with
        | nil => simp
        | append_singleton rs p ih =>
          intro c hc; rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hc
          split_ifs at hc
          · exact ih c hc
          · rcases List.mem_append.1 hc with h | h
            · exact ih c h
            · rw [List.mem_singleton.1 h]
              exact fun q hq ↦ List.mem_range.1 (List.mem_filter.1 (List.mem_filter.1 hq).1).1
      by_cases h0 : e = []
      · subst h0; exact hpos.trans_le hnN
      · exact (hsub act e he _
          (by rw [getLastD_eq_getLast_of_ne_nil h0]; exact List.getLast_mem h0)).trans_le hnN
  have htail_of_2 : ∀ (p : RawPoly) (q : RawMonom) (tl : RawPoly) (u v : ℕ)
      (huN : u < N) (hvN : v < N) (c₁ c₂ c₀ : ℚ),
      p = (q, 1) :: tl → RawPoly.WF N p → q.length = 2 →
      rawToMvPoly N p = monomial (rawToMonom N q) 1 + MvPolynomial.C c₁ * X ⟨u, huN⟩ +
        MvPolynomial.C c₂ * X ⟨v, hvN⟩ + MvPolynomial.C c₀ →
      c₁.den ∣ Δ_D * Δ_D → c₂.den ∣ Δ_D * Δ_D → c₀.den ∣ Δ_D * Δ_D →
      |c₁| + |c₂| + |c₀| ≤ ((4 * K_D * K_D : ℕ) : ℚ) →
      RawMonom.WF N q ∧ q.length = 2 ∧
      RawPolyBounded N 1 (Δ_D * Δ_D) ((4 * K_D * K_D : ℕ) : ℚ) tl := by
    intro p q tl u v huN hvN c₁ c₂ c₀ hpe hpw hql hmv hd1 hd2 hd0 hsum
    have hpw' : RawPoly.WF N ((q, (1 : ℚ)) :: tl) := hpe ▸ hpw
    have htlw : RawPoly.WF N tl := ⟨fun s hs ↦ hpw'.1 s (List.mem_cons_of_mem _ hs),
      (List.pairwise_cons.1 hpw'.2).2⟩
    have htl_mv : rawToMvPoly N tl =
        MvPolynomial.C c₁ * X ⟨u, huN⟩ + MvPolynomial.C c₂ * X ⟨v, hvN⟩ + MvPolynomial.C c₀ := by
      have hce : rawToMvPoly N ((q, (1 : ℚ)) :: tl) =
          monomial (rawToMonom N q) 1 + rawToMvPoly N tl := rawToMvPoly_cons N (q, 1) tl
      rw [← hpe, hmv] at hce; linear_combination hce.symm
    have huw : RawMonom.WF N [u] :=
      ⟨List.pairwise_singleton _ _, fun x hx ↦ by rw [List.mem_singleton.1 hx]; exact huN⟩
    have hvw : RawMonom.WF N [v] :=
      ⟨List.pairwise_singleton _ _, fun x hx ↦ by rw [List.mem_singleton.1 hx]; exact hvN⟩
    have hb1 : RawPolyBounded N 1 (Δ_D * Δ_D) |c₁| (rawPolyMonom [u] c₁) := by
      rw [rawPolyMonom_eq_ite]; split_ifs with h0
      · exact ⟨⟨by simp, .nil⟩, by simp, abs_nonneg _⟩
      · exact ⟨⟨fun s hs ↦ by rw [List.mem_singleton.1 hs]; exact ⟨huw, h0⟩,
            List.pairwise_singleton _ _⟩,
          fun s hs ↦ by rw [List.mem_singleton.1 hs]; exact ⟨le_rfl, hd1⟩,
          by simp only [List.map_singleton, List.sum_singleton, le_refl]⟩
    have hb2 : RawPolyBounded N 1 (Δ_D * Δ_D) |c₂| (rawPolyMonom [v] c₂) := by
      rw [rawPolyMonom_eq_ite]; split_ifs with h0
      · exact ⟨⟨by simp, .nil⟩, by simp, abs_nonneg _⟩
      · exact ⟨⟨fun s hs ↦ by rw [List.mem_singleton.1 hs]; exact ⟨hvw, h0⟩,
            List.pairwise_singleton _ _⟩,
          fun s hs ↦ by rw [List.mem_singleton.1 hs]; exact ⟨le_rfl, hd2⟩,
          by simp only [List.map_singleton, List.sum_singleton, le_refl]⟩
    have hb0 : RawPolyBounded N 1 (Δ_D * Δ_D) |c₀| (rawPolyConst c₀) := by
      rw [rawPolyConst_eq_ite]; split_ifs with h0
      · exact ⟨⟨by simp, .nil⟩, by simp, abs_nonneg _⟩
      · exact ⟨⟨fun s hs ↦ by rw [List.mem_singleton.1 hs]; exact ⟨⟨.nil, by simp⟩, h0⟩,
            List.pairwise_singleton _ _⟩,
          fun s hs ↦ by rw [List.mem_singleton.1 hs]; exact ⟨by simp, hd0⟩,
          by simp only [List.map_singleton, List.sum_singleton, le_refl]⟩
    have hΔ2 : 1 ≤ Δ_D * Δ_D := Nat.mul_pos hΔD hΔD
    set built := rawPolyAdd (rawPolyAdd (rawPolyMonom [u] c₁) (rawPolyMonom [v] c₂))
      (rawPolyConst c₀)
    have hbb := rawPolyAdd_bounded hΔ2 (rawPolyAdd_bounded hΔ2 hb1 hb2) hb0
    have hsingle_eq : ∀ (w : ℕ) (hw : w < N), rawToMonom N [w] = Finsupp.single ⟨w, hw⟩ 1 :=
      fun _ hw ↦ rawToMonom_singleton hw
    have hbuilt_mv : rawToMvPoly N built = rawToMvPoly N tl := by
      rw [(rawPolyAdd_spec (rawPolyAdd_spec hb1.1 hb2.1).1 hb0.1).2,
        (rawPolyAdd_spec hb1.1 hb2.1).2,
        (rawPolyMonom_spec huw c₁).2, (rawPolyMonom_spec hvw c₂).2,
        (rawPolyConst_spec N c₀).2, htl_mv, hsingle_eq u huN, hsingle_eq v hvN]
      simp [X, C_mul_monomial]
    have htl_eq : tl = built := rawToMvPoly_injective htlw hbb.1 hbuilt_mv.symm
    rw [htl_eq]
    exact ⟨(hpw'.1 (q, 1) List.mem_cons_self).1, hql, hbb.1, hbb.2.1, hbb.2.2.trans hsum⟩
  have hpair_monom : ∀ (u v : ℕ) (hu : u < N) (hv : v < N),
      monomial (rawToMonom N [u, v]) (1 : ℚ) = X ⟨u, hu⟩ * X ⟨v, hv⟩ := fun u v hu hv ↦ by
    simp [rawToMonom_pair hu hv, X, monomial_mul_monomial]
  have hK_ineq : ∀ x y : ℚ, |x| ≤ K_D → |y| ≤ K_D →
      |x| + |y| + |x * y| ≤ ((4 * K_D * K_D : ℕ) : ℚ) := fun x y hx hy ↦ by
    have hK1 : (1 : ℚ) ≤ K_D := by exact_mod_cast (by omega : 1 ≤ K_D)
    have hxy : |x * y| ≤ (K_D : ℚ) * K_D := by
      rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (by positivity)
    have hx2 : |x| ≤ (K_D : ℚ) * K_D := hx.trans (le_mul_of_one_le_right (by positivity) hK1)
    have hy2 : |y| ≤ (K_D : ℚ) * K_D := hy.trans (le_mul_of_one_le_right (by positivity) hK1)
    push_cast; nlinarith
  have hneg_den : ∀ q : ℚ, (-q).den = q.den := Rat.neg_den
  rcases List.mem_append.1 hg with h1 | h2
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h1
    set r := e.getLastD 0; have hrN := hs2_N e he
    set b1 := dl.getD ((netDomIndices n' m net' r).getD 0 0) 0
    set b2 := dl.getD ((netDomIndices n' m net' r).getD 1 0) 0
    obtain ⟨hw, hmv, ⟨tl, hcons⟩, _⟩ := rawDomainPoly_spec hrN [b1, b2]
    obtain ⟨hd1, ha1⟩ := hdl_rat ((netDomIndices n' m net' r).getD 0 0)
    obtain ⟨hd2, ha2⟩ := hdl_rat ((netDomIndices n' m net' r).getD 1 0)
    have hsp := htail_of_2 _ [r, r] tl r r hrN hrN (-b1) (-b2) (b1 * b2) hcons hw rfl
      (by rw [hmv, hpair_monom r r hrN hrN]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, map_neg, map_mul]
          ring)
      ((hneg_den b1).symm ▸ hd1.trans (Nat.dvd_mul_right _ _))
      ((hneg_den b2).symm ▸ hd2.trans (Nat.dvd_mul_right _ _))
      (rat_mul_den_dvd hd1 hd2)
      (by rw [abs_neg, abs_neg]; exact hK_ineq b1 b2 ha1 ha2)
    rw [hcons]; exact hsp
  · set allR := ((size2RawClasses n' m net').map fun e ↦ [e.getLastD 0]) ++
      (buildCPCBlks n' m net').map Prod.fst
    simp only [List.mem_flatMap, List.mem_range, List.mem_filter,
      crossTwoFanRawGB_eq_flatMap, List.mem_filterMap] at h2
    obtain ⟨i, hi, j, ⟨hj, _⟩, y, hy, z, hz, hopt⟩ := h2
    have hrepN : ∀ (k : ℕ) (hk : k < allR.length), ∀ u ∈ allR.getD k [], u < N :=
      fun k hk u hu ↦ by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
          Option.getD_some] at hu
        rcases List.mem_append.1 (List.getElem_mem hk) with hs | hc
        · obtain ⟨e, he, heq⟩ := List.mem_map.1 hs; rw [← heq, List.mem_singleton] at hu
          exact hu ▸ hs2_N e he
        · obtain ⟨pr, hpr, heq⟩ := List.mem_map.1 hc
          obtain ⟨xi, _, rfl⟩ := List.mem_map.1 hpr; rw [← heq] at hu
          exact (List.mem_range.1 (List.mem_filter.1 hu).1).trans_le hnN
    have hyN := hrepN i hi y hy; have hzN := hrepN j hj z hz
    by_cases hc : netIsComplete n' m net' y z
    · simp [hc] at hopt
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hopt
    cases hf : netFindTwoFan n' m net' y z with
    | none => rw [hf] at hopt; cases hopt
    | some ab =>
      rw [hf] at hopt; dsimp only at hopt
      obtain ⟨hda, haa⟩ := hdl_rat ab.1; obtain ⟨hdb, hab⟩ := hdl_rat ab.2
      set a := dl.getD ab.1 0; set b := dl.getD ab.2 0
      by_cases h1 : y < z
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hopt; rw [← hopt]
        obtain ⟨hw, hmv, ⟨tl, hcons⟩, _⟩ := rawTwoFanPoly_spec h1 hzN a b
        have hsp := htail_of_2 _ [y, z] tl y z hyN hzN (-b) (-a) (a * b) hcons hw rfl
          (by rw [hmv, hpair_monom y z hyN hzN]; simp only [map_neg, map_mul]; ring)
          ((hneg_den b).symm ▸ hdb.trans (Nat.dvd_mul_right _ _))
          ((hneg_den a).symm ▸ hda.trans (Nat.dvd_mul_right _ _))
          (rat_mul_den_dvd hda hdb)
          (by rw [abs_neg, abs_neg, add_comm |b|]; exact hK_ineq a b haa hab)
        rw [hcons]; exact hsp
      · by_cases h2 : z < y
        · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hopt; rw [← hopt]
          obtain ⟨hw, hmv, ⟨tl, hcons⟩, _⟩ := rawTwoFanPoly_spec h2 hyN b a
          have hsp := htail_of_2 _ [z, y] tl z y hzN hyN (-a) (-b) (b * a) hcons hw rfl
            (by rw [hmv, hpair_monom z y hzN hyN]; simp only [map_neg, map_mul]; ring)
            ((hneg_den a).symm ▸ hda.trans (Nat.dvd_mul_right _ _))
            ((hneg_den b).symm ▸ hdb.trans (Nat.dvd_mul_right _ _))
            (rat_mul_den_dvd hdb hda)
            (by rw [abs_neg, abs_neg, mul_comm b a]; exact hK_ineq a b haa hab)
          rw [hcons]; exact hsp
        · simp [h1, h2] at hopt

private def quadReduceOne (quadG : List RawPoly) (t : RawTerm) :
    RawPoly × RawPoly × RawCert :=
  match quadG.find? (fun g ↦ (rawMonomDiv t.1 (g.headD ([], 0)).1).isSome) with
  | none => ([], [t], [])
  | some g =>
      let ν := (rawMonomDiv t.1 (g.headD ([], 0)).1).getD []
      let cof := rawPolyMonom ν t.2
      (rawPolyMonomMul (-t.2) ν g.tail, [], if cof.isEmpty then [] else [(cof, g)])

private theorem polytime_quadReduceOne :
    ComputableInPolyTime (fun z : List RawPoly × RawTerm ↦ quadReduceOne z.1 z.2)
      (encPair (encList encRawPoly) encRawTerm)
      (encPair encRawPoly (encPair encRawPoly encRawCert)) := by
  let encZ := encPair (encList encRawPoly) encRawTerm
  have hhdM : ComputableInPolyTime (fun g : RawPoly ↦ (g.headD ([], 0)).1)
      encRawPoly encRawMonom :=
    (ComputableInPolyTime.headD (encA := encRawTerm) (encL := encRawPoly) ([], 0)).fst'
  have hdivOpt := polytime_rawMonomDiv.comp
    ((ComputableInPolyTime.fst encZ encRawPoly).snd'.fst'.prod
     (hhdM.comp (ComputableInPolyTime.snd encZ encRawPoly)))
  have hmatches := ComputableInPolyTime.filterWith hdivOpt.optionIsSome
    ComputableInPolyTime.id' (ComputableInPolyTime.fst _ _)
  have hg := (ComputableInPolyTime.headD
    (encA := encRawPoly) (encL := encList encRawPoly) []).comp hmatches
  have ht := ComputableInPolyTime.snd (encList encRawPoly) encRawTerm
  have hν := (polytime_rawMonomDiv.comp (ht.fst'.prod (hhdM.comp hg))).optionGetDWithInput
    (ComputableInPolyTime.const (encOut := encRawMonom) [])
  have htr := polytime_rawPolyMonomMul.comp
    (((polytime_ratNeg.comp ht.snd').prod hν).prod
     ((ComputableInPolyTime.listTail encRawTerm).comp hg))
  have hcof := polytime_rawPolyMonom.comp (hν.prod ht.snd')
  have hce := ((ComputableInPolyTime.listIsEmpty' encRawTerm).comp hcof).ite
    (ComputableInPolyTime.const (encOut := encRawCert) [])
    ((polytime_listSingleton encRawCertEntry).comp (hcof.prod hg))
  refine (((ComputableInPolyTime.listIsEmpty' encRawPoly).comp hmatches).ite
    ((ComputableInPolyTime.const (encOut := encRawPoly) []).prod
     (((polytime_listSingleton encRawTerm).comp ht).prod
      (ComputableInPolyTime.const (encOut := encRawCert) [])))
    (htr.prod ((ComputableInPolyTime.const (encOut := encRawPoly) []).prod hce))).of_enc_eq
    fun z ↦ ?_
  have hf : ∀ (ls : List RawPoly) (p : RawPoly → Bool), ls.find? p = (ls.filter p).head? := by
    intro ls p; induction ls with
    | nil => rfl
    | cons a as ih =>
      rw [List.find?_cons, List.filter_cons]
      cases p a
      · exact ih
      · rfl
  congr 1; dsimp only [quadReduceOne, Function.comp_apply]; rw [hf]
  have hmatch : ∀ fl : List RawPoly,
      (match fl.head? with
        | none => (([], [z.2], []) : RawPoly × RawPoly × RawCert)
        | some g =>
          let ν := (rawMonomDiv z.2.1 (g.headD ([], 0)).1).getD []
          let cof := rawPolyMonom ν z.2.2
          (rawPolyMonomMul (-z.2.2) ν g.tail, [], if cof.isEmpty then [] else [(cof, g)])) =
      if fl.isEmpty = true then ([], [z.2], [])
      else
        let g := fl.headD []
        let ν := (rawMonomDiv z.2.1 (g.headD ([], 0)).1).getD []
        let cof := rawPolyMonom ν z.2.2
        (rawPolyMonomMul (-z.2.2) ν g.tail, [], if cof.isEmpty then [] else [(cof, g)]) := by
    intro fl; cases fl <;> rfl
  exact hmatch _

private theorem rawPolyBounded_filter {N d Δ : ℕ} {S : ℚ} {p : RawPoly} (pr : RawTerm → Bool)
    (hp : RawPolyBounded N d Δ S p) : RawPolyBounded N d Δ S (p.filter pr) := by
  obtain ⟨hw, hb, hs⟩ := hp
  refine ⟨⟨fun t ht ↦ hw.1 t (List.mem_filter.1 ht).1, hw.2.filter pr⟩,
    fun t ht ↦ hb t (List.mem_filter.1 ht).1, ?_⟩
  have hsub : ((p.filter pr).map fun t ↦ |t.2|).sum ≤ (p.map fun t ↦ |t.2|).sum := by
    clear hw hb hs
    induction p with
    | nil => simp
    | cons t ts ih =>
      rw [List.filter_cons, List.map_cons, List.sum_cons]
      cases pr t
      · simp only [Bool.false_eq_true, ↓reduceIte]
        linarith [abs_nonneg t.2]
      · simp only [↓reduceIte, List.map_cons, List.sum_cons]
        linarith
  exact hsub.trans hs

private theorem rawPolyBounded_mono {N d Δ₁ Δ₂ : ℕ} {S₁ S₂ : ℚ} {p : RawPoly}
    (hd : Δ₁ ∣ Δ₂) (hs : S₁ ≤ S₂) (hp : RawPolyBounded N d Δ₁ S₁ p) :
    RawPolyBounded N d Δ₂ S₂ p :=
  ⟨hp.1, fun t ht ↦ ⟨(hp.2.1 t ht).1, (hp.2.1 t ht).2.trans hd⟩, hp.2.2.trans hs⟩

private theorem rawPolyBounded_foldl_add {N d Δ M₀ M₁ : ℕ} (hΔ : 1 ≤ Δ)
    (init : RawPoly) (ls : List RawPoly)
    (hi : RawPolyBounded N d Δ (M₀ : ℚ) init)
    (hls : ∀ p ∈ ls, RawPolyBounded N d Δ (M₁ : ℚ) p) :
    RawPolyBounded N d Δ ((M₀ + ls.length * M₁ : ℕ) : ℚ) (ls.foldl rawPolyAdd init) := by
  revert hls
  induction ls using List.reverseRecOn with
  | nil => intro _; simpa using hi
  | append_singleton rs p ih =>
    intro hls; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h3 := rawPolyAdd_bounded hΔ
      (ih fun q hq ↦ hls q (List.mem_append_left _ hq)) (hls p (by simp))
    refine ⟨h3.1, h3.2.1, h3.2.2.trans_eq ?_⟩
    rw [List.length_append, List.length_singleton]; push_cast; ring

private theorem poly_le_add {a b C1 C2 P : ℕ} (hP : 1 ≤ P) (hC : C1 + b ≤ C2) (ha : a ≤ C1 * P) :
    a + b ≤ C2 * P :=
  (Nat.add_le_add ha (Nat.le_mul_of_pos_right b hP)).trans
    ((Nat.add_mul C1 b P).symm ▸ Nat.mul_le_mul_right P hC)

private theorem polytime_reduceOneLevelStep {D : Finset ℚ} (Γ : Language D) (d deg : ℕ)
    (hdeg : deg ≤ d)
    {prevFn : RawInstance × RawPoly → RawPoly × RawPoly × RawCert}
    (hprev : ComputableInPolyTime prevFn encProveIn
      (encPair encRawPoly (encPair encRawPoly encRawCert)))
    (hprev_b : ∃ Cp kp : ℕ, ∀ x : RawInstance × RawPoly, ∃ N Δ M : ℕ, 1 ≤ Δ ∧
      N ≤ Cp * ((encProveIn x).length + 1) ^ kp ∧
      Δ.size ≤ Cp * ((encProveIn x).length + 1) ^ kp ∧
      M.size ≤ Cp * ((encProveIn x).length + 1) ^ kp ∧
      x.1.1 ≤ N ∧
      RawPolyBounded N d Δ (M : ℚ) (prevFn x).1 ∧
      RawPolyBounded N d Δ (M : ℚ) (prevFn x).2.1) :
    let nextFn : RawInstance × RawPoly → RawPoly × RawPoly × RawCert := fun x ↦
      let net := stabilizePC D.card (langProjTable Γ) x.1
      reduceOneLevel D d (buildCPCBlks x.1.1 D.card net)
        (buildQuadG (domList D) x.1.1 D.card net) (prevFn x) deg
    ComputableInPolyTime nextFn encProveIn
      (encPair encRawPoly (encPair encRawPoly encRawCert)) ∧
    (∃ Cn kn : ℕ, ∀ x : RawInstance × RawPoly, ∃ N Δ M : ℕ, 1 ≤ Δ ∧
      N ≤ Cn * ((encProveIn x).length + 1) ^ kn ∧
      Δ.size ≤ Cn * ((encProveIn x).length + 1) ^ kn ∧
      M.size ≤ Cn * ((encProveIn x).length + 1) ^ kn ∧
      x.1.1 ≤ N ∧
      RawPolyBounded N d Δ (M : ℚ) (nextFn x).1 ∧
      RawPolyBounded N d Δ (M : ℚ) (nextFn x).2.1) := by
  have hcb_poly := polytime_cpcBlks Γ
  have hqg_poly := polytime_quadG Γ
  generalize stabilizePC D.card (langProjTable Γ) = stab at hcb_poly hqg_poly ⊢
  obtain ⟨Δ_D, K_D, hΔD, hKD, hdom_rat⟩ := domain_rat_bounds D
  obtain ⟨_, _, hdiv_wf, ⟨Δ_C, M_C, L_C, hΔC, hMC, hLC, hdiv_bnd⟩⟩ := cpcLocalDivLookup_spec D d
  obtain ⟨Cp, kp, hpb⟩ := hprev_b
  have hdl_rat : ∀ i, ((domList D).getD i 0).den ∣ Δ_D ∧
      |(domList D).getD i 0| ≤ (K_D : ℚ) := fun i ↦ hdom_rat _ (by
    by_cases hi : i < (domList D).length
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact ((domList_spec D).2.1 _).1 (List.getElem_mem hi)
    · exact Or.inl (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_not_gt hi)]))
  have hterm_le : ∀ {N Δ M : ℕ} {p : RawPoly}, RawPolyBounded N d Δ (M : ℚ) p →
      ∀ t ∈ p, RawMonom.WF N t.1 ∧ t.2 ≠ 0 ∧ t.1.length ≤ d ∧ t.2.den ∣ Δ ∧ |t.2| ≤ (M : ℚ) :=
    fun ⟨hw, hb, hs⟩ t ht ↦ ⟨(hw.1 t ht).1, (hw.1 t ht).2, (hb t ht).1, (hb t ht).2,
      (List.single_le_sum
        (fun x hx ↦ by
          obtain ⟨u, _, rfl⟩ := List.mem_map.1 hx
          exact abs_nonneg _)
        |t.2| (List.mem_map_of_mem (f := fun u : RawTerm ↦ |u.2|) ht)).trans hs⟩
  have hdeg_len := (ComputableInPolyTime.length_list encUnary).comp
    (ComputableInPolyTime.snd encProveIn encRawTerm).fst'
  have hhigh := ComputableInPolyTime.filterWith
    (polytime_unaryEq.comp (hdeg_len.prod (ComputableInPolyTime.const (encOut := encUnary) deg)))
    ComputableInPolyTime.id' hprev.fst'
  have hlow := ComputableInPolyTime.filterWith
    (polytime_unaryLt.comp (hdeg_len.prod (ComputableInPolyTime.const (encOut := encUnary) deg)))
    ComputableInPolyTime.id' hprev.fst'
  have hcpcMap := ComputableInPolyTime.mapWith (polytime_reduceTermAllCPC D d) hcb_poly hhigh
  let A1 := (L_C * M_C) ^ d
  have hcpc_each : ∀ (x : RawInstance × RawPoly) {N Δ M : ℕ}, 1 ≤ Δ → x.1.1 ≤ N →
      RawPolyBounded N d Δ (M : ℚ) (prevFn x).1 →
      ∀ p ∈ (((prevFn x).1.filter fun t ↦ t.1.length == deg).map
        (reduceTermAllCPC D d (buildCPCBlks x.1.1 D.card (stab x.1)))).map Prod.fst,
      RawPolyBounded N d (Δ * Δ_C ^ d) ((M * A1 : ℕ) : ℚ) p := by
    intro x N Δ M hΔ hnN hcb p hp
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hp
    obtain ⟨t, htf, rfl⟩ := List.mem_map.1 hpr
    obtain ⟨htm, htl⟩ := List.mem_filter.1 htf
    obtain ⟨htw, htnz, _, htd, hta⟩ := hterm_le hcb t htm
    exact reduceTermAllCPC_bounded D d hΔC hMC hLC hdiv_wf hdiv_bnd x.1.1 _ hΔ hnN hdeg t
      htw htnz (beq_iff_eq.1 htl) htd hta
  have hmid := polytime_sumBoundedPolys d hlow
    ((ComputableInPolyTime.map (ComputableInPolyTime.fst encRawPoly encRawCert)).comp hcpcMap)
    ⟨Cp + Δ_C ^ d + A1 + 4, kp, fun x ↦ by
      obtain ⟨N, Δ, M, hΔ, hNL, hlΔ, hlM, hnN, hcb, _⟩ := hpb x
      have h1P : 1 ≤ ((encProveIn x).length + 1) ^ kp := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hs1 := (size_mul_le Δ (Δ_C ^ d)).trans (Nat.add_le_add_left (size_le_self _) _)
      have hs2 := (size_mul_le M A1).trans (Nat.add_le_add_left (size_le_self _) _)
      exact ⟨N, Δ * Δ_C ^ d, M, M * A1, Nat.mul_pos hΔ (Nat.pow_pos hΔC),
        hNL.trans (Nat.mul_le_mul_right _ (by omega)),
        hs1.trans (poly_le_add h1P (by omega) hlΔ),
        hlM.trans (Nat.mul_le_mul_right _ (by omega)),
        hs2.trans (poly_le_add h1P (by omega) hlM),
        rawPolyBounded_mono (Nat.dvd_mul_right _ _) le_rfl (rawPolyBounded_filter _ hcb),
        hcpc_each x hΔ hnN hcb⟩⟩
  have hcert1 := (ComputableInPolyTime.listAppend encRawCertEntry).comp
    (hprev.snd'.snd'.prod ((ComputableInPolyTime.flatten encRawCertEntry).comp
      ((ComputableInPolyTime.map (ComputableInPolyTime.snd encRawPoly encRawCert)).comp hcpcMap)))
  obtain ⟨cm1, km1, hcm1_len⟩ := hcpcMap.polyBounded_length.exists_le
  let Cm := 2 * Cp + cm1 + Δ_C ^ d + A1 + 8
  let km := kp + km1
  let midFn : RawInstance × RawPoly → RawPoly := fun x ↦
    ((((prevFn x).1.filter fun t ↦ t.1.length == deg).map
      (reduceTermAllCPC D d (buildCPCBlks x.1.1 D.card (stab x.1)))).map Prod.fst).foldl rawPolyAdd
      ((prevFn x).1.filter fun t ↦ decide (t.1.length < deg))
  have hmid_spec : ∀ x : RawInstance × RawPoly, ∃ N Δ₁ M₁ : ℕ, 1 ≤ Δ₁ ∧
      N ≤ Cm * ((encProveIn x).length + 1) ^ km ∧
      Δ₁.size ≤ Cm * ((encProveIn x).length + 1) ^ km ∧
      M₁.size ≤ Cm * ((encProveIn x).length + 1) ^ km ∧
      x.1.1 ≤ N ∧
      RawPolyBounded N d Δ₁ (M₁ : ℚ) (midFn x) ∧
      RawPolyBounded N d Δ₁ (M₁ : ℚ) (prevFn x).2.1 := fun x ↦ by
    obtain ⟨N, Δ, M, hΔ, hNL, hlΔ, hlM, hnN, hcb, hrb⟩ := hpb x
    set L := (encProveIn x).length
    have hp1 : (L + 1) ^ kp ≤ (L + 1) ^ km := Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
    have hp2 : (L + 1) ^ km1 ≤ (L + 1) ^ km := Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
    have hp0 : 1 ≤ (L + 1) ^ km := Nat.one_le_pow _ _ (Nat.succ_pos _)
    set ls := ((((prevFn x).1.filter fun t ↦ t.1.length == deg).map
      (reduceTermAllCPC D d (buildCPCBlks x.1.1 D.card (stab x.1)))).map Prod.fst)
    have hls_len : ls.length ≤ cm1 * (L + 1) ^ km := by
      rw [List.length_map]
      exact ((SizedListEncoding.length_le (encA := encPair encRawPoly encRawCert)
        (encL := encList (encPair encRawPoly encRawCert)) _).trans (hcm1_len x)).trans
        (Nat.mul_le_mul_left cm1 hp2)
    have hNL' : N ≤ Cp * (L + 1) ^ km := hNL.trans (Nat.mul_le_mul_left Cp hp1)
    have hlΔ' : Δ.size ≤ Cp * (L + 1) ^ km := hlΔ.trans (Nat.mul_le_mul_left Cp hp1)
    have hlM' : M.size ≤ Cp * (L + 1) ^ km := hlM.trans (Nat.mul_le_mul_left Cp hp1)
    have hsΔ := (size_mul_le Δ (Δ_C ^ d)).trans (Nat.add_le_add_left (size_le_self _) _)
    have hsM : (M + ls.length * (M * A1)).size ≤ (2 * M.size + ls.length) + (A1 + 1) := by
      have h1 := size_add_le M (ls.length * (M * A1))
      have h2 := size_mul_le ls.length (M * A1)
      have h3 := size_mul_le M A1
      have h4 := size_le_self ls.length
      have h5 := size_le_self A1
      omega
    have h2M : 2 * M.size + ls.length ≤ (2 * Cp + cm1) * (L + 1) ^ km := by
      simp only [Nat.add_mul, Nat.mul_assoc]; omega
    exact ⟨N, Δ * Δ_C ^ d, M + ls.length * (M * A1), Nat.mul_pos hΔ (Nat.pow_pos hΔC),
      hNL'.trans (Nat.mul_le_mul_right _ (by dsimp [Cm]; omega)),
      hsΔ.trans (poly_le_add hp0 (by dsimp [Cm]; omega) hlΔ'),
      hsM.trans (poly_le_add hp0 (by dsimp [Cm]; omega) h2M),
      hnN,
      rawPolyBounded_foldl_add (Nat.mul_pos hΔ (Nat.pow_pos hΔC)) _ ls
        (rawPolyBounded_mono (Nat.dvd_mul_right _ _) le_rfl (rawPolyBounded_filter _ hcb))
        (hcpc_each x hΔ hnN hcb),
      rawPolyBounded_mono (Nat.dvd_mul_right _ _) (by exact_mod_cast Nat.le_add_right M _) hrb⟩
  have hhigh2 := ComputableInPolyTime.filterWith
    (polytime_unaryEq.comp (hdeg_len.prod (ComputableInPolyTime.const (encOut := encUnary) deg)))
    ComputableInPolyTime.id' hmid
  have hlow2 := ComputableInPolyTime.filterWith
    (polytime_unaryLt.comp (hdeg_len.prod (ComputableInPolyTime.const (encOut := encUnary) deg)))
    ComputableInPolyTime.id' hmid
  have hqMap := ComputableInPolyTime.mapWith polytime_quadReduceOne hqg_poly hhigh2
  let A2 := 4 * K_D * K_D
  have hq_each : ∀ (x : RawInstance × RawPoly) {N Δ₁ M₁ : ℕ}, 1 ≤ Δ₁ → x.1.1 ≤ N →
      RawPolyBounded N d Δ₁ (M₁ : ℚ) (midFn x) →
      ∀ t ∈ (midFn x).filter (fun t ↦ t.1.length == deg),
      let r := quadReduceOne (buildQuadG (domList D) x.1.1 D.card (stab x.1)) t
      RawPolyBounded N d (Δ₁ * (Δ_D * Δ_D)) ((M₁ * A2 : ℕ) : ℚ) r.1 ∧
      RawPolyBounded N d (Δ₁ * (Δ_D * Δ_D)) ((M₁ * A2 : ℕ) : ℚ) r.2.1 := by
    intro x N Δ₁ M₁ _ hnN hmb t htf
    obtain ⟨htw, htnz, htd_le, htd, hta⟩ := hterm_le hmb t (List.mem_filter.1 htf).1
    have hA2_pos : 1 ≤ A2 := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    dsimp only [quadReduceOne]
    cases hf : (buildQuadG (domList D) x.1.1 D.card (stab x.1)).find?
        (fun g ↦ (rawMonomDiv t.1 (g.headD ([], 0)).1).isSome) with
    | none =>
      refine ⟨⟨⟨by simp, .nil⟩, by simp, by positivity⟩,
        ⟨⟨fun u hu ↦ by rw [List.mem_singleton.1 hu]; exact ⟨htw, htnz⟩,
            List.pairwise_singleton _ _⟩,
          fun u hu ↦ ?_, ?_⟩⟩
      · rw [List.mem_singleton.1 hu]
        exact ⟨htd_le, htd.trans (Nat.dvd_mul_right _ _)⟩
      · rw [List.map_singleton, List.sum_singleton]
        exact hta.trans (by exact_mod_cast Nat.le_mul_of_pos_right M₁ hA2_pos)
    | some g =>
      obtain ⟨hhdw, hhdl, htail_b⟩ :=
        buildQuadG_tail_bounds D hΔD hKD hdl_rat x.1.1 _ hnN g (List.mem_of_find?_eq_some hf)
      have hfs := List.find?_some hf
      obtain ⟨ν, hνe⟩ := Option.isSome_iff_exists.1 hfs
      obtain ⟨hνw, _, hνl⟩ := (rawMonomDiv_spec htw hhdw).1 ν hνe
      simp only [hνe, Option.getD_some]
      have hmb' := rawPolyMonomMul_bounded (d₁ := ν.length) (Δ₁ := Δ₁) (K := (M₁ : ℚ))
        (by positivity) ((Rat.neg_den t.2).symm ▸ htd) ((abs_neg t.2).trans_le hta)
        hνw le_rfl htail_b
      exact ⟨⟨hmb'.1, fun u hu ↦ ⟨(hmb'.2.1 u hu).1.trans (by omega), (hmb'.2.1 u hu).2⟩,
          by simpa [Nat.cast_mul, A2] using hmb'.2.2⟩,
        ⟨⟨by simp, .nil⟩, by simp, by positivity⟩⟩
  let encRC := encPair encRawPoly encRawCert
  have hnextLow := polytime_sumBoundedPolys d hlow2
    ((ComputableInPolyTime.map (ComputableInPolyTime.fst encRawPoly encRC)).comp hqMap)
    ⟨Cm + Δ_D * Δ_D + A2 + 4, km, fun x ↦ by
      obtain ⟨N, Δ₁, M₁, hΔ1, hNL, hlΔ1, hlM1, hnN, hmb, _⟩ := hmid_spec x
      have h1P : 1 ≤ ((encProveIn x).length + 1) ^ km := Nat.one_le_pow _ _ (by omega)
      have hs1 := (size_mul_le Δ₁ (Δ_D * Δ_D)).trans (Nat.add_le_add_left (size_le_self _) _)
      have hs2 := (size_mul_le M₁ A2).trans (Nat.add_le_add_left (size_le_self _) _)
      refine ⟨N, Δ₁ * (Δ_D * Δ_D), M₁, M₁ * A2,
        Nat.mul_pos hΔ1 (Nat.mul_pos hΔD hΔD),
        hNL.trans (Nat.mul_le_mul_right _ (by omega)),
        hs1.trans (poly_le_add h1P (by omega) hlΔ1),
        hlM1.trans (Nat.mul_le_mul_right _ (by omega)),
        hs2.trans (poly_le_add h1P (by omega) hlM1),
        rawPolyBounded_mono (Nat.dvd_mul_right _ _) le_rfl (rawPolyBounded_filter _ hmb),
        fun p hp ↦ ?_⟩
      dsimp only [Function.comp_apply] at hp
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hp
      obtain ⟨t, htf, rfl⟩ := List.mem_map.1 hpr
      exact (hq_each x hΔ1 hnN hmb t htf).1⟩
  have hnextRem := polytime_sumBoundedPolys d hprev.snd'.fst'
    ((ComputableInPolyTime.map (ComputableInPolyTime.snd encRawPoly encRC).fst').comp hqMap)
    ⟨Cm + Δ_D * Δ_D + A2 + 4, km, fun x ↦ by
      obtain ⟨N, Δ₁, M₁, hΔ1, hNL, hlΔ1, hlM1, hnN, hmb, hrb⟩ := hmid_spec x
      have h1P : 1 ≤ ((encProveIn x).length + 1) ^ km := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hs1 := (size_mul_le Δ₁ (Δ_D * Δ_D)).trans (Nat.add_le_add_left (size_le_self _) _)
      have hs2 := (size_mul_le M₁ A2).trans (Nat.add_le_add_left (size_le_self _) _)
      refine ⟨N, Δ₁ * (Δ_D * Δ_D), M₁, M₁ * A2,
        Nat.mul_pos hΔ1 (Nat.mul_pos hΔD hΔD),
        hNL.trans (Nat.mul_le_mul_right _ (by omega)),
        hs1.trans (poly_le_add h1P (by omega) hlΔ1),
        hlM1.trans (Nat.mul_le_mul_right _ (by omega)),
        hs2.trans (poly_le_add h1P (by omega) hlM1),
        rawPolyBounded_mono (Nat.dvd_mul_right _ _) le_rfl hrb,
        fun p hp ↦ ?_⟩
      dsimp only [Function.comp_apply] at hp
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hp
      obtain ⟨t, htf, rfl⟩ := List.mem_map.1 hpr
      exact (hq_each x hΔ1 hnN hmb t htf).2⟩
  have hnextCert := (ComputableInPolyTime.listAppend encRawCertEntry).comp
    (hcert1.prod ((ComputableInPolyTime.flatten encRawCertEntry).comp
      ((ComputableInPolyTime.map (ComputableInPolyTime.snd encRawPoly encRC).snd').comp hqMap)))
  obtain ⟨cq, kq, hcq_len⟩ := hqMap.polyBounded_length.exists_le
  let Cn := 2 * Cm + cq + Δ_D * Δ_D + A2 + 8
  let kn := km + kq
  refine ⟨(hnextLow.prod (hnextRem.prod hnextCert)).of_enc_eq fun _ ↦ rfl, ⟨Cn, kn, fun x ↦ ?_⟩⟩
  obtain ⟨N, Δ₁, M₁, hΔ1, hNL, hlΔ1, hlM1, hnN, hmb, hrb⟩ := hmid_spec x
  set L := (encProveIn x).length
  have hp1 : (L + 1) ^ km ≤ (L + 1) ^ kn := Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
  have hp2 : (L + 1) ^ kq ≤ (L + 1) ^ kn := Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
  have hp0 : 1 ≤ (L + 1) ^ kn := Nat.one_le_pow _ _ (Nat.succ_pos _)
  set qList := ((midFn x).filter fun t ↦ t.1.length == deg).map
    (quadReduceOne (buildQuadG (domList D) x.1.1 D.card (stab x.1)))
  have hqlen : qList.length ≤ cq * (L + 1) ^ kn :=
    ((SizedListEncoding.length_le (encA := encPair encRawPoly encRC)
      (encL := encList (encPair encRawPoly encRC)) qList).trans (hcq_len x)).trans
      (Nat.mul_le_mul_left cq hp2)
  have hNL' : N ≤ Cm * (L + 1) ^ kn := hNL.trans (Nat.mul_le_mul_left Cm hp1)
  have hlΔ1' : Δ₁.size ≤ Cm * (L + 1) ^ kn := hlΔ1.trans (Nat.mul_le_mul_left Cm hp1)
  have hlM1' : M₁.size ≤ Cm * (L + 1) ^ kn := hlM1.trans (Nat.mul_le_mul_left Cm hp1)
  have hΔ2 : 1 ≤ Δ₁ * (Δ_D * Δ_D) := Nat.mul_pos hΔ1 (Nat.mul_pos hΔD hΔD)
  have hsΔ := (size_mul_le Δ₁ (Δ_D * Δ_D)).trans (Nat.add_le_add_left (size_le_self _) _)
  have hsM : (M₁ + qList.length * (M₁ * A2)).size ≤ (2 * M₁.size + qList.length) + (A2 + 1) := by
    have h1 := size_add_le M₁ (qList.length * (M₁ * A2))
    have h2 := size_mul_le qList.length (M₁ * A2)
    have h3 := size_mul_le M₁ A2
    have h4 := size_le_self qList.length
    have h5 := size_le_self A2
    omega
  have h2M : 2 * M₁.size + qList.length ≤ (2 * Cm + cq) * (L + 1) ^ kn := by
    simp only [Nat.add_mul, Nat.mul_assoc]; omega
  refine ⟨N, Δ₁ * (Δ_D * Δ_D), M₁ + qList.length * (M₁ * A2), hΔ2,
    hNL'.trans (Nat.mul_le_mul_right _ (by dsimp [Cn]; omega)),
    hsΔ.trans (poly_le_add hp0 (by dsimp [Cn]; omega) hlΔ1'),
    hsM.trans (poly_le_add hp0 (by dsimp [Cn]; omega) h2M),
    hnN, ?_, ?_⟩
  · have hb_l := rawPolyBounded_foldl_add hΔ2
      ((midFn x).filter fun t ↦ decide (t.1.length < deg)) (qList.map Prod.fst)
      (rawPolyBounded_mono (Nat.dvd_mul_right _ _) le_rfl
        (rawPolyBounded_filter (fun t ↦ decide (t.1.length < deg)) hmb))
      fun p hp ↦ by
        obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hp
        obtain ⟨t, htf, rfl⟩ := List.mem_map.1 hpr
        exact (hq_each x hΔ1 hnN hmb t htf).1
    rwa [List.length_map] at hb_l
  · have hb_r := rawPolyBounded_foldl_add hΔ2 (prevFn x).2.1 (qList.map fun u ↦ u.2.1)
      (rawPolyBounded_mono (Nat.dvd_mul_right _ _) le_rfl hrb)
      fun p hp ↦ by
        obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hp
        obtain ⟨t, htf, rfl⟩ := List.mem_map.1 hpr
        exact (hq_each x hΔ1 hnN hmb t htf).2
    rwa [List.length_map] at hb_r

/-- **Polynomial-time computability of `dualDiscProveRaw` and `dualDiscProveMembership`** for every
fixed finite domain `D : Finset ℚ`, language `Γ : Language D`, and degree bound `d : ℕ`. -/
theorem polytime_dualDiscProveMembership {D : Finset ℚ} (Γ : Language D) (d : ℕ) :
    ComputableInPolyTime (dualDiscProveRaw D d (langProjTable Γ))
      (encPair encRawInstance encRawPoly) (encOption encRawCert) ∧
    ComputableInPolyTime (dualDiscProveMembership Γ d)
      (encIMPdInput Γ d) (encOption encRawCert) := by
  obtain ⟨Δ_D, K_D, hΔD, hKD, hdom_rat⟩ := domain_rat_bounds D
  have hfold_levels : ∀ degs : List ℕ, (∀ deg ∈ degs, deg ≤ d) →
      let stFn : RawInstance × RawPoly → RawPoly × RawPoly × RawCert := fun x ↦
        let net := stabilizePC D.card (langProjTable Γ) x.1
        let s1 := x.2.map (elimLinTerm d (buildLinSubTable (domList D) x.1.1 D.card net))
        degs.foldl (reduceOneLevel D d (buildCPCBlks x.1.1 D.card net)
          (buildQuadG (domList D) x.1.1 D.card net))
          ((s1.map Prod.fst).foldl rawPolyAdd [], [], (s1.map Prod.snd).flatten)
      ComputableInPolyTime stFn encProveIn
        (encPair encRawPoly (encPair encRawPoly encRawCert)) ∧
      (∃ C k : ℕ, ∀ x : RawInstance × RawPoly, ∃ N Δ M : ℕ, 1 ≤ Δ ∧
        N ≤ C * ((encProveIn x).length + 1) ^ k ∧
        Δ.size ≤ C * ((encProveIn x).length + 1) ^ k ∧
        M.size ≤ C * ((encProveIn x).length + 1) ^ k ∧
        x.1.1 ≤ N ∧
        RawPolyBounded N d Δ (M : ℚ) (stFn x).1 ∧
        RawPolyBounded N d Δ (M : ℚ) (stFn x).2.1) := by
    intro degs; induction degs using List.reverseRecOn with
    | nil =>
      intro _
      have hcc := polytime_stage1CurCert Γ d
      have hs1 := polytime_stage1Mapped Γ d
      obtain ⟨c0, k0, hlen_s1⟩ := hs1.polyBounded_length.exists_le
      refine ⟨hcc.fst'.prod
        ((ComputableInPolyTime.const (encOut := encRawPoly) []).prod hcc.snd'),
        ⟨c0 + Δ_D ^ d + (2 * K_D) ^ d + 8, k0 + 1, fun x ↦ ?_⟩⟩
      obtain ⟨hnN, htN⟩ := rawProveIn_var_bound x
      obtain ⟨Δ₀, M₀, hΔ0, hlΔ0, hlM0, hrf_b, _⟩ := rawPoly_input_denom_l1 x.2
      set L := (encProveIn x).length
      have hrfL : (encRawPoly x.2).length ≤ L := by
        change _ ≤ (encPair encRawInstance encRawPoly x).length; rw [length_encPair]; omega
      set s1 := x.2.map (elimLinTerm d
        (buildLinSubTable (domList D) x.1.1 D.card (stabilizePC D.card (langProjTable Γ) x.1)))
      have hs1_len : s1.length ≤ c0 * (L + 1) ^ k0 :=
        (SizedListEncoding.length_le (encA := encPair encRawPoly encRawCert)
          (encL := encList (encPair encRawPoly encRawCert)) s1).trans (hlen_s1 x)
      have hp1 : L + 1 ≤ (L + 1) ^ (k0 + 1) := by
        simpa using Nat.pow_le_pow_right (Nat.succ_pos L) (by omega : 1 ≤ k0 + 1)
      have hp2 : (L + 1) ^ k0 ≤ (L + 1) ^ (k0 + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos L) (Nat.le_succ k0)
      have hp0 : 1 ≤ (L + 1) ^ (k0 + 1) := Nat.one_le_pow _ _ (Nat.succ_pos L)
      have hΔ : 1 ≤ Δ₀ * Δ_D ^ d := Nat.mul_pos hΔ0 (Nat.pow_pos hΔD)
      have hsΔ := (size_mul_le Δ₀ (Δ_D ^ d)).trans (Nat.add_le_add_left (size_le_self _) _)
      have hsM : (s1.length * (M₀ * (2 * K_D) ^ d)).size ≤
          (s1.length + M₀.size) + (2 * K_D) ^ d := by
        have h1 := size_mul_le s1.length (M₀ * (2 * K_D) ^ d)
        have h2 := size_mul_le M₀ ((2 * K_D) ^ d)
        have h3 := size_le_self s1.length; have h4 := size_le_self ((2 * K_D) ^ d); omega
      have hM0_p : M₀.size ≤ 2 * (L + 1) ^ (k0 + 1) := by omega
      have hΔ0_p : Δ₀.size ≤ 2 * (L + 1) ^ (k0 + 1) := by omega
      have hs1_p : s1.length ≤ c0 * (L + 1) ^ (k0 + 1) :=
        hs1_len.trans (Nat.mul_le_mul_left c0 hp2)
      have hsM_p : s1.length + M₀.size ≤ (c0 + 2) * (L + 1) ^ (k0 + 1) := by
        rw [Nat.add_mul]; omega
      have hcur_b := rawPolyBounded_foldl_add hΔ [] (s1.map Prod.fst) (M₀ := 0)
        ⟨⟨by simp, .nil⟩, by simp, by simp⟩ fun p hp ↦ by
          obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hp
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hpr
          exact elimLinTerm_bounded D d hΔD hKD hdom_rat x.1.1 _ t hΔ0 hnN (htN t ht)
            (hrf_b t ht).1 (hrf_b t ht).2
      rw [Nat.zero_add, List.length_map] at hcur_b
      exact ⟨L + 1, Δ₀ * Δ_D ^ d, s1.length * (M₀ * (2 * K_D) ^ d), hΔ,
        hp1.trans (Nat.le_mul_of_pos_left _ (by omega)),
        hsΔ.trans (poly_le_add hp0 (by omega) hΔ0_p),
        hsM.trans (poly_le_add hp0 (by omega) hsM_p),
        hnN, hcur_b, ⟨⟨by simp, .nil⟩, by simp, by positivity⟩⟩
    | append_singleton rs deg ih =>
      intro hdegs
      obtain ⟨hprev, hprev_b⟩ := ih fun a ha ↦ hdegs a (List.mem_append_left _ ha)
      obtain ⟨hnxt, hnxt_b⟩ := polytime_reduceOneLevelStep Γ d deg (hdegs deg (by simp))
        hprev hprev_b
      exact ⟨hnxt.of_enc_eq fun _ ↦ congrArg _ (by simp [List.foldl_append]),
        let ⟨Cn, kn, hsp⟩ := hnxt_b
        ⟨Cn, kn, fun x ↦ by simpa [List.foldl_append] using hsp x⟩⟩
  obtain ⟨hfin, _⟩ := hfold_levels ((List.range (d + 1)).reverse) fun deg hdeg ↦
    Nat.lt_succ_iff.1 (List.mem_range.1 (List.mem_reverse.1 hdeg))
  have hri := ComputableInPolyTime.fst encRawInstance encRawPoly
  have hrf := ComputableInPolyTime.snd encRawInstance encRawPoly
  have hnet := hri.fst'.prod ((polytime_stabilizePC D.card (langProjTable_wf Γ)).comp hri)
  have hsat_out := ((ComputableInPolyTime.listIsEmpty' encRawTerm).comp hfin.snd'.fst').ite
    ((ComputableInPolyTime.optionSome encRawCert).comp hfin.snd'.snd')
    (ComputableInPolyTime.const (encOut := encOption encRawCert) none)
  have hunsat_out := ((ComputableInPolyTime.listIsEmpty' encRawTerm).comp hrf).ite
    (ComputableInPolyTime.const (encOut := encOption encRawCert) (some []))
    ((ComputableInPolyTime.optionSome encRawCert).comp
      ((polytime_listSingleton encRawCertEntry).comp
        (hrf.prod (ComputableInPolyTime.const (encOut := encRawPoly) [([], (1 : ℚ))]))))
  have hn0_out := ((ComputableInPolyTime.listIsEmpty' encRawTerm).comp hrf).ite
    (ComputableInPolyTime.const (encOut := encOption encRawCert) (some []))
    (ComputableInPolyTime.const (encOut := encOption encRawCert) none)
  have hraw : ComputableInPolyTime (dualDiscProveRaw D d (langProjTable Γ))
      encProveIn (encOption encRawCert) :=
    (((polytime_rawHasEmptyRel (langProjTable Γ)).comp hri).ite hunsat_out
      ((polytime_unaryEq.comp
          (hri.fst'.prod (ComputableInPolyTime.const (encOut := encUnary) 0))).ite hn0_out
        ((ComputableInPolyTime.const (encOut := encBool) (decide (D.card = 0))).ite hunsat_out
          (((polytime_netHasEmptyDom D.card).comp hnet).ite hunsat_out hsat_out)))).of_enc_eq
    fun x ↦ by
      congr 1
      rw [dualDiscProveRaw_eq_stage2]
      dsimp only [Function.comp_apply]
      by_cases h1 : rawHasEmptyRel (langProjTable Γ) x.1 = true
      · simp [h1]
      by_cases h2 : x.1.1 = 0
      · simp [h1, h2]
      by_cases h3 : D.card = 0
      · simp [h1, h2, h3]
      by_cases h4 : netHasEmptyDom x.1.1 D.card (stabilizePC D.card (langProjTable Γ) x.1) = true
      · simp [h1, h2, h3, h4]
      simp only [h1, h2, h3, h4, beq_iff_eq, decide_eq_true_eq, ↓reduceIte]
  have hinp_id : ComputableInPolyTime
      (fun inp : IMPdInput Γ d ↦ (instanceToRaw Γ inp.inst, mvPolyToRaw inp.poly))
      (encIMPdInput Γ d) encProveIn := ComputableInPolyTime.of_eq fun _ ↦ rfl
  exact ⟨hraw, (hraw.comp hinp_id).of_enc_eq fun _ ↦ rfl⟩

end CertPolyStage2

end Papers.arxiv_2410_22102
