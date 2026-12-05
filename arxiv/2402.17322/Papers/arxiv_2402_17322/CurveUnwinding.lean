module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy M. Chan, Qizheng He, Jie Xue,
   "Enclosing Points with Geometric Objects", arXiv:2402.17322,
   https://arxiv.org/abs/2402.17322. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17322.CurveUnwindingCaseD

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Curve Cycle Unwinding into Simple Closed Jordan Curves (Appendix B)

This module completes the curve-cycle unwinding theorem of Chan, He, and Xue, *Enclosing Points
with Geometric Objects* (`arXiv:2402.17322`, Appendix B, `main.tex:532-539`), unconditionally
under standard Lean axioms.

Given a closed cycle `C` of `m` `CurveSubarc`s drawn from an `s`-intersecting family of
`PlanarCurve`s (`PairwiseInterBound s 𝒪 curve`), `exists_unwindCurveCycle` decomposes `C` into a
list `Ps` of simple closed Jordan curve cycles (`IsSimpleCurveCycle`) preserving `curveCycleWind`
off `curveCycleTrace curve C`, inheriting traces and host-curve indices from `C`, and satisfying
`(Ps.map List.length).sum ≤ curveUnwindBound s C.length ≤ 12 * (s + 1) * C.length`.

## Main results

- `exists_unwindCurveCycle`: every closed `m`-arc cycle on an `s`-intersecting family unwinds into
  simple closed Jordan curve cycles with total edge count at most `curveUnwindBound s m`.
-/

public section

namespace Papers.arxiv_2402_17322

open Complex Metric Set

section CurveUnwindingProof

/-- Arithmetic subadditivity of `curveUnwindBound` under cycle splitting (`m₁ + m₂ ≤ m + 2`). -/
private theorem curveUnwindBound_eq_mul (s : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    curveUnwindBound s n = (s + 1) * (if n = 2 then 2 else 4 * (3 * n - 6)) := by
  by_cases h2 : n = 2
  · subst h2; rw [curveUnwindBound_two]; simp [mul_comm]
  · rw [curveUnwindBound_of_three_le s (by omega), ite_eq_right h2]; ring

private theorem curveUnwindBound_add_le {s m₁ m₂ m : ℕ}
    (h1 : 2 ≤ m₁) (h2 : 2 ≤ m₂) (hm1 : m₁ < m) (hm2 : m₂ < m) (hsum : m₁ + m₂ ≤ m + 2) :
    curveUnwindBound s m₁ + curveUnwindBound s m₂ ≤ curveUnwindBound s m := by
  rw [curveUnwindBound_eq_mul s h1, curveUnwindBound_eq_mul s h2,
    curveUnwindBound_eq_mul s (by omega), ← mul_add]
  refine Nat.mul_le_mul_left (s + 1) ?_
  split_ifs <;> omega

/-- Monotonicity of `curveUnwindBound s` for `2 ≤ m₁ ≤ m₂`. -/
private theorem curveUnwindBound_mono {s m₁ m₂ : ℕ} (h1 : 2 ≤ m₁) (hle : m₁ ≤ m₂) :
    curveUnwindBound s m₁ ≤ curveUnwindBound s m₂ := by
  rw [curveUnwindBound_eq_mul s h1, curveUnwindBound_eq_mul s (by omega)]
  refine Nat.mul_le_mul_left (s + 1) ?_
  split_ifs <;> omega

/-- **General curve-cycle unwinding (`main.tex:532-539`)**: every closed `m`-arc cycle `C` drawn
from an `s`-intersecting family of `PlanarCurve`s unwinds into simple closed Jordan curve cycles
preserving `curveCycleWind` off `curveCycleTrace curve C`, inheriting traces and host-curve
indices, and having total edge count at most `curveUnwindBound s C.length`. -/
theorem exists_unwindCurveCycle {ι : Type*} {s : ℕ} {𝒪 : Finset ι} {curve : ι → PlanarCurve}
    (hpw : PairwiseInterBound s 𝒪 curve) (C : List (CurveSubarc ι))
    (hC_mem : ∀ e ∈ C, e.idx ∈ 𝒪) (hcl : IsClosedCurveCycle curve C) :
    ∃ Ps : List (List (CurveSubarc ι)),
      (∀ P ∈ Ps, IsSimpleCurveCycle curve P) ∧
      (∀ P ∈ Ps, curveCycleTrace curve P ⊆ curveCycleTrace curve C) ∧
      (∀ P ∈ Ps, ∀ e ∈ P, e.idx ∈ C.map CurveSubarc.idx) ∧
      (∀ z, z ∉ curveCycleTrace curve C →
        curveCycleWind curve C z = (Ps.map fun P ↦ curveCycleWind curve P z).sum) ∧
      (Ps.map List.length).sum ≤ curveUnwindBound s C.length := by
  classical
  have hstrong : ∀ m : ℕ, ∀ (C : List (CurveSubarc ι)), C.length = m →
      (∀ e ∈ C, e.idx ∈ 𝒪) → IsClosedCurveCycle curve C →
      ∃ Ps : List (List (CurveSubarc ι)),
        (∀ P ∈ Ps, IsSimpleCurveCycle curve P) ∧
        (∀ P ∈ Ps, curveCycleTrace curve P ⊆ curveCycleTrace curve C) ∧
        (∀ P ∈ Ps, ∀ e ∈ P, e.idx ∈ C.map CurveSubarc.idx) ∧
        (∀ z, z ∉ curveCycleTrace curve C →
          curveCycleWind curve C z = (Ps.map fun P ↦ curveCycleWind curve P z).sum) ∧
        (Ps.map List.length).sum ≤ curveUnwindBound s C.length := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro C hlen hC_mem hcl
      have hm2 : 2 ≤ m := hlen ▸ hcl.two_le_length
      by_cases h2 : m = 2
      · rcases C with _ | ⟨e₀, _ | ⟨e₁, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
        · omega
        · omega
        · obtain ⟨Ps, h1, h2', h3, h4, h5⟩ := unwind_digon hpw e₀ e₁
            (hC_mem _ (by simp)) (hC_mem _ (by simp)) hcl
          exact ⟨Ps, h1, h2', h3, h4, by simpa [curveUnwindBound_two] using h5⟩
        · omega
      have hm3 : 3 ≤ m := by omega
      -- Helper: split any closed cycle `Q` of length `≤ m + 2` at a repeated vertex `Q[0].src =
      -- Q[k].src`
      -- with `2 ≤ k < m` and `2 ≤ Q.length - k < m`, applying `ih` to both halves!
      have hsplit_and_ih : ∀ (Q : List (CurveSubarc ι)),
          IsClosedCurveCycle curve Q →
          curveCycleTrace curve Q ⊆ curveCycleTrace curve C →
          (∀ e ∈ Q, e.idx ∈ C.map CurveSubarc.idx) →
          (∀ z, z ∉ curveCycleTrace curve C →
            curveCycleWind curve C z = curveCycleWind curve Q z) →
          Q.length ≤ m + 2 →
          ∀ (k : ℕ) (hk2 : 2 ≤ k) (hkm : k < m) (hmk2 : 2 ≤ Q.length - k)
            (hmkm : Q.length - k < m),
            (Q[0]'(by omega)).src curve = (Q[k]'(by omega)).src curve →
            ∃ Ps : List (List (CurveSubarc ι)),
              (∀ P ∈ Ps, IsSimpleCurveCycle curve P) ∧
              (∀ P ∈ Ps, curveCycleTrace curve P ⊆ curveCycleTrace curve C) ∧
              (∀ P ∈ Ps, ∀ e ∈ P, e.idx ∈ C.map CurveSubarc.idx) ∧
              (∀ z, z ∉ curveCycleTrace curve C →
                curveCycleWind curve C z = (Ps.map fun P ↦ curveCycleWind curve P z).sum) ∧
              (Ps.map List.length).sum ≤ curveUnwindBound s C.length := by
        intro Q hQ_cl hQ_tr hQ_idx hQ_wind hQ_len k hk2 hkm hmk2 hmkm heq
        have hkmQ : k < Q.length := by omega
        obtain ⟨h1_cl, h2_cl, h1_tr, h2_tr, hwind_sum⟩ :=
          split_at_repeated_vertex hQ_cl (by omega) hkmQ heq
        have hlen1 : (Q.take k).length = k := List.length_take_of_le hkmQ.le
        have hlen2 : (Q.drop k).length = Q.length - k := List.length_drop
        have h1_mem : ∀ e ∈ Q.take k, e.idx ∈ 𝒪 := fun e he ↦ by
          obtain ⟨e', he', heq'⟩ := List.mem_map.mp (hQ_idx e (List.mem_of_mem_take he))
          exact heq' ▸ hC_mem e' he'
        have h2_mem : ∀ e ∈ Q.drop k, e.idx ∈ 𝒪 := fun e he ↦ by
          obtain ⟨e', he', heq'⟩ := List.mem_map.mp (hQ_idx e (List.mem_of_mem_drop he))
          exact heq' ▸ hC_mem e' he'
        obtain ⟨Ps₁, hPs₁_s, hPs₁_tr, hPs₁_idx, hPs₁_w, hPs₁_l⟩ :=
          ih k hkm (Q.take k) hlen1 h1_mem h1_cl
        obtain ⟨Ps₂, hPs₂_s, hPs₂_tr, hPs₂_idx, hPs₂_w, hPs₂_l⟩ :=
          ih (Q.length - k) hmkm (Q.drop k) hlen2 h2_mem h2_cl
        refine ⟨Ps₁ ++ Ps₂, ?_, ?_, ?_, ?_, ?_⟩
        · intro P hP
          rcases List.mem_append.mp hP with h | h
          · exact hPs₁_s P h
          · exact hPs₂_s P h
        · intro P hP
          rcases List.mem_append.mp hP with h | h
          · exact (hPs₁_tr P h).trans (h1_tr.trans hQ_tr)
          · exact (hPs₂_tr P h).trans (h2_tr.trans hQ_tr)
        · intro P hP e he
          rcases List.mem_append.mp hP with h | h
          · obtain ⟨e', he', heq'⟩ := List.mem_map.mp (hPs₁_idx P h e he)
            exact heq' ▸ hQ_idx e' (List.mem_of_mem_take he')
          · obtain ⟨e', he', heq'⟩ := List.mem_map.mp (hPs₂_idx P h e he)
            exact heq' ▸ hQ_idx e' (List.mem_of_mem_drop he')
        · intro z hz
          have hz1 : z ∉ curveCycleTrace curve (Q.take k) := fun h ↦ hz (hQ_tr (h1_tr h))
          have hz2 : z ∉ curveCycleTrace curve (Q.drop k) := fun h ↦ hz (hQ_tr (h2_tr h))
          rw [List.map_append, List.sum_append, ← hPs₁_w z hz1, ← hPs₂_w z hz2, ← hwind_sum z,
            ← hQ_wind z hz]
        · rw [List.map_append, List.sum_append, hlen]
          rw [hlen1] at hPs₁_l; rw [hlen2] at hPs₂_l
          exact (Nat.add_le_add hPs₁_l hPs₂_l).trans
            (curveUnwindBound_add_le hk2 hmk2 hkm hmkm (by omega))
      -- Helper: split head of a closed cycle `S` at an interior parameter `t₀`.
      have hsplit_head : ∀ (S : List (CurveSubarc ι)) (hS_cl : IsClosedCurveCycle curve S)
          (_hS_tr : curveCycleTrace curve S ⊆ curveCycleTrace curve C)
          (_hS_idx : ∀ e ∈ S, e.idx ∈ C.map CurveSubarc.idx)
          (_hS_w : ∀ z, z ∉ curveCycleTrace curve C →
            curveCycleWind curve C z = curveCycleWind curve S z)
          {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (S[0]'(List.length_pos_of_ne_nil hS_cl.ne_nil)).a
            (S[0]'(List.length_pos_of_ne_nil hS_cl.ne_nil)).b),
          ∃ (S' : List (CurveSubarc ι)) (hS'len : S'.length = S.length + 1),
            IsClosedCurveCycle curve S' ∧
            curveCycleTrace curve S' ⊆ curveCycleTrace curve C ∧
            (∀ e ∈ S', e.idx ∈ C.map CurveSubarc.idx) ∧
            (∀ z, z ∉ curveCycleTrace curve C →
              curveCycleWind curve C z = curveCycleWind curve S' z) ∧
            (S'[1]'(by have := List.length_pos_of_ne_nil hS_cl.ne_nil; omega)).src curve =
              (curve (S[0]'(List.length_pos_of_ne_nil hS_cl.ne_nil)).idx).gamma t₀ ∧
            (∀ r (hr : 1 ≤ r) (hrS : r < S.length),
              S'[r + 1]'(by omega) = S[r]'hrS) := by
        intro S hS_cl hS_tr hS_idx hS_w t₀ ht₀
        rcases S with _ | ⟨e₀, rest⟩
        · exact absurd rfl hS_cl.ne_nil
        simp only [List.getElem_cons_zero] at ht₀ ⊢
        obtain ⟨eL, eR, heL_idx, heR_idx, hsL, hmid, hsR, hdR, hL_sub, hR_sub, _, hwind⟩ :=
          split_curveSubarc curve e₀ ht₀
        obtain ⟨hS'_cl, hS'_tr, hS'_w⟩ :=
          replace_head_with_split hS_cl hsL (hmid.trans hsR.symm) hdR hL_sub hR_sub hwind
        refine ⟨eL :: eR :: rest, by simp, hS'_cl, hS'_tr.trans hS_tr, ?_,
          fun z hz ↦ (hS_w z hz).trans (hS'_w z (fun h ↦ hz (hS_tr h))),
          by simpa using hsR, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact heL_idx ▸ hS_idx e₀ List.mem_cons_self
          · rcases List.mem_cons.mp he' with rfl | he''
            · exact heR_idx ▸ hS_idx e₀ List.mem_cons_self
            · exact hS_idx e (List.mem_cons_of_mem _ he'')
        · intro r hr hrS
          rcases r with _ | r'
          · omega
          · simp
      -- Case A: repeated start vertex (`¬ NoRepVert curve C`).
      by_cases hA : NoRepVert curve C
      swap
      · have hex : ∃ (i j : ℕ) (hi : i < C.length) (hj : j < C.length), i < j ∧
            (C[i]'hi).src curve = (C[j]'hj).src curve := by
          by_contra hall
          push Not at hall
          apply hA
          rw [noRepVert_iff, List.nodup_iff_injective_getElem]
          intro ⟨i, hi⟩ ⟨j, hj⟩ heq
          simp only [List.length_map] at hi hj
          simp only [List.getElem_map] at heq
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · exact absurd heq (hall i j hi hj hlt)
          · rfl
          · exact absurd heq.symm (hall j i hj hi hgt)
        obtain ⟨i, j, hi, hj, hij, heq⟩ := hex
        let Q := C.rotate i
        obtain ⟨hQ_cl, hQ_tr, hQ_w, hQ_mem⟩ := isClosedCurveCycle_rotate hcl i
        change IsClosedCurveCycle curve Q at hQ_cl
        change curveCycleTrace curve Q = _ at hQ_tr
        change ∀ z, curveCycleWind curve Q z = _ at hQ_w
        change ∀ e ∈ Q, _ at hQ_mem
        have hQ_len : Q.length = C.length := List.length_rotate C i
        have hQ0 : (Q[0]'(by omega)).src curve = (Q[j - i]'(by omega)).src curve := by
          dsimp only [Q]
          rw [List.getElem_rotate, List.getElem_rotate]
          simp only [zero_add, Nat.mod_eq_of_lt hi,
            show j - i + i = j by omega, Nat.mod_eq_of_lt hj]
          exact heq
        have hk2 : 2 ≤ j - i := by
          by_contra hlt
          have h1 : j - i = 1 := by omega
          have hlink := isClosedCurveCycle_link hQ_cl 0 (by omega)
          simp only [zero_add, Nat.mod_eq_of_lt (show 1 < Q.length by omega)] at hlink
          simp only [h1] at hQ0
          have hse : ((Q[0]'(by omega)).toPlanarCurve curve).gamma 0 =
              ((Q[0]'(by omega)).toPlanarCurve curve).gamma 1 := by
            rw [CurveSubarc.gamma_zero_eq_src, CurveSubarc.gamma_one_eq_dst, hQ0, hlink]
          exact ((Q[0]'(by omega)).toPlanarCurve curve).start_ne_end hse
        have hmk2 : 2 ≤ Q.length - (j - i) := by
          by_contra hlt
          have h1 : Q.length - (j - i) = 1 := by omega
          have hlast : Q.length - 1 = j - i := by omega
          have hlink := hQ_cl.close (by omega)
          simp only [hlast] at hlink
          have hse : ((Q[j - i]'(by omega)).toPlanarCurve curve).gamma 0 =
              ((Q[j - i]'(by omega)).toPlanarCurve curve).gamma 1 := by
            rw [CurveSubarc.gamma_zero_eq_src, CurveSubarc.gamma_one_eq_dst, ← hQ0, hlink]
          exact ((Q[j - i]'(by omega)).toPlanarCurve curve).start_ne_end hse
        exact hsplit_and_ih Q hQ_cl hQ_tr.subset
          (fun e he ↦ List.mem_map.mpr ⟨e, hQ_mem e he, rfl⟩)
          (fun z _ ↦ (hQ_w z).symm) (by omega) (j - i) hk2 (by omega) hmk2 (by omega) hQ0
      -- Case B: non-consecutive arc intersection (`¬ NoNonConsecInter curve C`).
      by_cases hB : NoNonConsecInter curve C
      swap
      · rw [noNonConsecInter_iff] at hB
        push Not at hB
        obtain ⟨i, hi, j, hj, hij, h1, h2', hnot_disj⟩ := hB
        obtain ⟨z, hzi, hzj⟩ := Set.not_disjoint_iff.mp hnot_disj
        -- Rotate `C` by `i` so the intersecting non-consecutive pair is `(R[0], R[d])`.
        let R := C.rotate i
        obtain ⟨hR_cl, hR_tr, hR_w, hR_mem⟩ := isClosedCurveCycle_rotate hcl i
        change IsClosedCurveCycle curve R at hR_cl
        change curveCycleTrace curve R = _ at hR_tr
        change ∀ z, curveCycleWind curve R z = _ at hR_w
        change ∀ e ∈ R, _ at hR_mem
        have hR_len : R.length = C.length := List.length_rotate C i
        have hR_A : NoRepVert curve R := noRepVert_rotate hA i
        let d : ℕ := (j + m - i) % m
        have hd_lt : d < m := Nat.mod_lt _ (by omega)
        have hdi : (d + i) % C.length = j := by
          rw [hlen]
          dsimp only [d]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show j + m - i + i = j + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hd_ne0 : d ≠ 0 := fun h0 ↦ by
          rw [h0, zero_add, Nat.mod_eq_of_lt hi] at hdi; exact hij hdi
        have hd_ne1 : d ≠ 1 := fun h1' ↦ by
          rw [h1', add_comm] at hdi; exact h1 hdi
        have hd_nem1 : d ≠ m - 1 := fun hm1' ↦ by
          have : (j + 1) % C.length = i := by
            rw [← hdi, hm1', hlen, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show m - 1 + i + 1 = i + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          exact h2' this
        have hd_ge2 : 2 ≤ d := by omega
        have hd_le : d ≤ m - 2 := by omega
        have hm4 : 4 ≤ m := by omega
        have hz0 : z ∈ ((R[0]'(by omega)).toPlanarCurve curve).toSet := by
          dsimp only [R]; rw [List.getElem_rotate]
          simpa [Nat.mod_eq_of_lt hi] using hzi
        have hzd : z ∈ ((R[d]'(by omega)).toPlanarCurve curve).toSet := by
          dsimp only [R]; rw [List.getElem_rotate]
          simpa [hdi] using hzj
        have hR_src_inj : ∀ p (hp : p < R.length), ∀ q (hq : q < R.length),
            (R[p]'hp).src curve = (R[q]'hq).src curve → p = q := by
          intro p hp q hq heq
          have hinj := List.nodup_iff_injective_getElem.mp ((noRepVert_iff _ _).mp hR_A)
          exact congrArg Fin.val (hinj (a₁ := ⟨p, by simpa using hp⟩)
            (a₂ := ⟨q, by simpa using hq⟩) (by simpa using heq))
        have hR_idx : ∀ e ∈ R, e.idx ∈ C.map CurveSubarc.idx := fun e he ↦
          List.mem_map.mpr ⟨e, hR_mem e he, rfl⟩
        -- Helper to extract interior parameter `t₀ ∈ Ioo e.a e.b` from `z ∈ e.openInterior`.
        have hparam_oo : ∀ (e : CurveSubarc ι), z ∈ (e.toPlanarCurve curve).openInterior →
            ∃ t₀ ∈ Set.Ioo e.a e.b, (curve e.idx).gamma t₀ = z := fun e hz_oo ↦ by
          rw [toPlanarCurve_openInterior_eq_Ioo] at hz_oo
          exact hz_oo
        by_cases hzd_oo : z ∈ ((R[d]'(by omega)).toPlanarCurve curve).openInterior
        · -- Rotate `R` by `d`, split `R[d]` at `z` to get `R_d'` of length `m + 1`.
          let Rd := R.rotate d
          obtain ⟨hRd_cl, hRd_tr, hRd_w, hRd_mem⟩ := isClosedCurveCycle_rotate hR_cl d
          change IsClosedCurveCycle curve Rd at hRd_cl
          change curveCycleTrace curve Rd = _ at hRd_tr
          change ∀ z, curveCycleWind curve Rd z = _ at hRd_w
          change ∀ e ∈ Rd, _ at hRd_mem
          have hRd_len : Rd.length = m := by rw [List.length_rotate, hR_len, hlen]
          have hRd0 : Rd[0]'(by omega) = R[d]'(by omega) := by
            dsimp only [Rd]; rw [List.getElem_rotate]
            simp [Nat.mod_eq_of_lt (show d < R.length by omega)]
          obtain ⟨td, htd_oo, htd_eq⟩ := hparam_oo (Rd[0]'(by omega)) (hRd0 ▸ hzd_oo)
          obtain ⟨Rd', hRd'_len, hRd'_cl, hRd'_tr, hRd'_idx, hRd'_w, hRd'1_src, hRd'_shift⟩ :=
            hsplit_head Rd hRd_cl (hRd_tr.subset.trans hR_tr.subset)
              (fun e he ↦ hR_idx e (hRd_mem e he))
              (fun w _ ↦ (hR_w w).symm.trans (hRd_w w).symm) htd_oo
          rw [htd_eq] at hRd'1_src
          have hRd'_R0 : Rd'[m - d + 1]'(by omega) = R[0]'(by omega) := by
            rw [hRd'_shift (m - d) (by omega) (by omega)]
            dsimp only [Rd]; rw [List.getElem_rotate]
            simp only [hR_len, hlen, show m - d + d = m by omega, Nat.mod_self]
          by_cases hz0_oo : z ∈ ((R[0]'(by omega)).toPlanarCurve curve).openInterior
          · -- Both `R[d]` and `R[0]` split at interior points → length `m + 2`.
            let S := Rd'.rotate (m - d + 1)
            obtain ⟨hS_cl, hS_tr, hS_w, hS_mem⟩ := isClosedCurveCycle_rotate hRd'_cl (m - d + 1)
            change IsClosedCurveCycle curve S at hS_cl
            change curveCycleTrace curve S = _ at hS_tr
            change ∀ z, curveCycleWind curve S z = _ at hS_w
            change ∀ e ∈ S, _ at hS_mem
            have hS_len : S.length = m + 1 := by rw [List.length_rotate, hRd'_len, hRd_len]
            have hS0 : S[0]'(by omega) = R[0]'(by omega) := by
              dsimp only [S]; rw [List.getElem_rotate]
              simp only [zero_add, Nat.mod_eq_of_lt (show m - d + 1 < Rd'.length by omega)]
              exact hRd'_R0
            have hS_d1 : S[d + 1]'(by omega) = Rd'[1]'(by omega) := by
              dsimp only [S]; rw [List.getElem_rotate]
              have hmod : (d + 1 + (m - d + 1)) % Rd'.length = 1 := by
                rw [hRd'_len, hRd_len, show d + 1 + (m - d + 1) = 1 + (m + 1) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              simp only [hmod]
            obtain ⟨t0, ht0_oo, ht0_eq⟩ := hparam_oo (S[0]'(by omega)) (hS0 ▸ hz0_oo)
            obtain ⟨S', hS'_len, hS'_cl, hS'_tr, hS'_idx, hS'_w, hS'1_src, hS'_shift⟩ :=
              hsplit_head S hS_cl (hS_tr.subset.trans hRd'_tr)
                (fun e he ↦ hRd'_idx e (hS_mem e he))
                (fun w hw ↦ (hRd'_w w hw).trans (hS_w w).symm) ht0_oo
            rw [ht0_eq] at hS'1_src
            have hS'_d2 : (S'[d + 2]'(by omega)).src curve = z := by
              rw [hS'_shift (d + 1) (by omega) (by omega), hS_d1]; exact hRd'1_src
            let Q := S'.rotate 1
            obtain ⟨hQ_cl, hQ_tr, hQ_w, hQ_mem⟩ := isClosedCurveCycle_rotate hS'_cl 1
            change IsClosedCurveCycle curve Q at hQ_cl
            change curveCycleTrace curve Q = _ at hQ_tr
            change ∀ z, curveCycleWind curve Q z = _ at hQ_w
            change ∀ e ∈ Q, _ at hQ_mem
            have hQ_len : Q.length = m + 2 := by rw [List.length_rotate, hS'_len, hS_len]
            have hQ_eq : (Q[0]'(by omega)).src curve = (Q[d + 1]'(by omega)).src curve := by
              dsimp only [Q]; rw [List.getElem_rotate, List.getElem_rotate]
              simp only [zero_add, Nat.mod_eq_of_lt (show 1 < S'.length by omega),
                Nat.mod_eq_of_lt (show d + 1 + 1 < S'.length by omega)]
              exact hS'1_src.trans hS'_d2.symm
            exact hsplit_and_ih Q hQ_cl (hQ_tr.subset.trans hS'_tr)
              (fun e he ↦ hS'_idx e (hQ_mem e he))
              (fun w hw ↦ (hS'_w w hw).trans (hQ_w w).symm) (by omega)
              (d + 1) (by omega) (by omega) (by omega) (by omega) hQ_eq
          · -- `z` is an endpoint of `R[0]` and interior to `R[d]`.
            rw [PlanarCurve.toSet_eq_openInterior_union_endpoints] at hz0
            rcases hz0.resolve_left hz0_oo with hz0_src | hz0_dst
            · rw [CurveSubarc.gamma_zero_eq_src] at hz0_src
              let Q := Rd'.rotate 1
              obtain ⟨hQ_cl, hQ_tr, hQ_w, hQ_mem⟩ := isClosedCurveCycle_rotate hRd'_cl 1
              change IsClosedCurveCycle curve Q at hQ_cl
              change curveCycleTrace curve Q = _ at hQ_tr
              change ∀ z, curveCycleWind curve Q z = _ at hQ_w
              change ∀ e ∈ Q, _ at hQ_mem
              have hQ_len : Q.length = m + 1 := by rw [List.length_rotate, hRd'_len, hRd_len]
              have hQ_eq : (Q[0]'(by omega)).src curve = (Q[m - d]'(by omega)).src curve := by
                dsimp only [Q]; rw [List.getElem_rotate, List.getElem_rotate]
                simp only [zero_add, Nat.mod_eq_of_lt (show 1 < Rd'.length by omega),
                  Nat.mod_eq_of_lt (show m - d + 1 < Rd'.length by omega), hRd'_R0]
                exact hRd'1_src.trans hz0_src
              exact hsplit_and_ih Q hQ_cl (hQ_tr.subset.trans hRd'_tr)
                (fun e he ↦ hRd'_idx e (hQ_mem e he))
                (fun w hw ↦ (hRd'_w w hw).trans (hQ_w w).symm) (by omega)
                (m - d) (by omega) (by omega) (by omega) (by omega) hQ_eq
            · rw [CurveSubarc.gamma_one_eq_dst] at hz0_dst
              have hlink01 := isClosedCurveCycle_link hR_cl 0 (by omega)
              simp only [zero_add, Nat.mod_eq_of_lt (show 1 < R.length by omega)] at hlink01
              have hRd'_R1 : Rd'[m - d + 2]'(by omega) = R[1]'(by omega) := by
                rw [hRd'_shift (m - d + 1) (by omega) (by omega)]
                dsimp only [Rd]; rw [List.getElem_rotate]
                have hmod : (m - d + 1 + d) % R.length = 1 := by
                  rw [hR_len, hlen, show m - d + 1 + d = 1 + m by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
                simp only [hmod]
              let Q := Rd'.rotate 1
              obtain ⟨hQ_cl, hQ_tr, hQ_w, hQ_mem⟩ := isClosedCurveCycle_rotate hRd'_cl 1
              change IsClosedCurveCycle curve Q at hQ_cl
              change curveCycleTrace curve Q = _ at hQ_tr
              change ∀ z, curveCycleWind curve Q z = _ at hQ_w
              change ∀ e ∈ Q, _ at hQ_mem
              have hQ_len : Q.length = m + 1 := by rw [List.length_rotate, hRd'_len, hRd_len]
              have hQ_eq : (Q[0]'(by omega)).src curve =
                  (Q[m - d + 1]'(by omega)).src curve := by
                dsimp only [Q]; rw [List.getElem_rotate, List.getElem_rotate]
                simp only [zero_add, Nat.mod_eq_of_lt (show 1 < Rd'.length by omega),
                  Nat.mod_eq_of_lt (show m - d + 1 + 1 < Rd'.length by omega), hRd'_R1]
                exact hRd'1_src.trans (hz0_dst.trans hlink01)
              exact hsplit_and_ih Q hQ_cl (hQ_tr.subset.trans hRd'_tr)
                (fun e he ↦ hRd'_idx e (hQ_mem e he))
                (fun w hw ↦ (hRd'_w w hw).trans (hQ_w w).symm) (by omega)
                (m - d + 1) (by omega) (by omega) (by omega) (by omega) hQ_eq
        · -- `z` is an endpoint of `R[d]`; by `hR_A`, `z` must be interior to `R[0]`.
          rw [PlanarCurve.toSet_eq_openInterior_union_endpoints] at hzd
          have hz_end_d := hzd.resolve_left hzd_oo
          have hz0_oo : z ∈ ((R[0]'(by omega)).toPlanarCurve curve).openInterior := by
            rw [PlanarCurve.toSet_eq_openInterior_union_endpoints] at hz0
            refine hz0.resolve_right fun hz_end_0 ↦ ?_
            have hlink01 := isClosedCurveCycle_link hR_cl 0 (by omega)
            simp only [zero_add, Nat.mod_eq_of_lt (show 1 < R.length by omega)] at hlink01
            have hlinkd := isClosedCurveCycle_link hR_cl d (by omega)
            simp only [Nat.mod_eq_of_lt (show d + 1 < R.length by omega)] at hlinkd
            rcases hz_end_0 with h0s | h0d <;> rcases hz_end_d with hds | hdd
            · rw [CurveSubarc.gamma_zero_eq_src] at h0s hds
              have := hR_src_inj 0 (by omega) d (by omega) (h0s.symm.trans hds); omega
            · rw [CurveSubarc.gamma_zero_eq_src] at h0s
              rw [CurveSubarc.gamma_one_eq_dst] at hdd
              have := hR_src_inj 0 (by omega) (d + 1) (by omega)
                (h0s.symm.trans (hdd.trans hlinkd)); omega
            · rw [CurveSubarc.gamma_one_eq_dst] at h0d
              rw [CurveSubarc.gamma_zero_eq_src] at hds
              have := hR_src_inj 1 (by omega) d (by omega)
                (hlink01.symm.trans (h0d.symm.trans hds)); omega
            · rw [CurveSubarc.gamma_one_eq_dst] at h0d hdd
              have := hR_src_inj 1 (by omega) (d + 1) (by omega)
                (hlink01.symm.trans (h0d.symm.trans (hdd.trans hlinkd))); omega
          obtain ⟨t0, ht0_oo, ht0_eq⟩ := hparam_oo (R[0]'(by omega)) hz0_oo
          obtain ⟨R', hR'_len, hR'_cl, hR'_tr, hR'_idx, hR'_w, hR'1_src, hR'_shift⟩ :=
            hsplit_head R hR_cl hR_tr.subset hR_idx (fun w _ ↦ (hR_w w).symm) ht0_oo
          rw [ht0_eq] at hR'1_src
          let Q := R'.rotate 1
          obtain ⟨hQ_cl, hQ_tr, hQ_w, hQ_mem⟩ := isClosedCurveCycle_rotate hR'_cl 1
          change IsClosedCurveCycle curve Q at hQ_cl
          change curveCycleTrace curve Q = _ at hQ_tr
          change ∀ z, curveCycleWind curve Q z = _ at hQ_w
          change ∀ e ∈ Q, _ at hQ_mem
          have hQ_len : Q.length = m + 1 := by rw [List.length_rotate, hR'_len, hR_len, hlen]
          rcases hz_end_d with hds | hdd
          · rw [CurveSubarc.gamma_zero_eq_src] at hds
            have hQ_eq : (Q[0]'(by omega)).src curve = (Q[d]'(by omega)).src curve := by
              dsimp only [Q]; rw [List.getElem_rotate, List.getElem_rotate]
              simp only [zero_add, Nat.mod_eq_of_lt (show 1 < R'.length by omega),
                Nat.mod_eq_of_lt (show d + 1 < R'.length by omega),
                hR'_shift d (by omega) (by omega)]
              exact hR'1_src.trans hds
            exact hsplit_and_ih Q hQ_cl (hQ_tr.subset.trans hR'_tr)
              (fun e he ↦ hR'_idx e (hQ_mem e he))
              (fun w hw ↦ (hR'_w w hw).trans (hQ_w w).symm) (by omega)
              d (by omega) (by omega) (by omega) (by omega) hQ_eq
          · rw [CurveSubarc.gamma_one_eq_dst] at hdd
            have hlinkd := isClosedCurveCycle_link hR_cl d (by omega)
            simp only [Nat.mod_eq_of_lt (show d + 1 < R.length by omega)] at hlinkd
            have hQ_eq : (Q[0]'(by omega)).src curve = (Q[d + 1]'(by omega)).src curve := by
              dsimp only [Q]; rw [List.getElem_rotate, List.getElem_rotate]
              simp only [zero_add, Nat.mod_eq_of_lt (show 1 < R'.length by omega),
                Nat.mod_eq_of_lt (show d + 1 + 1 < R'.length by omega),
                hR'_shift (d + 1) (by omega) (by omega)]
              exact hR'1_src.trans (hdd.trans hlinkd)
            exact hsplit_and_ih Q hQ_cl (hQ_tr.subset.trans hR'_tr)
              (fun e he ↦ hR'_idx e (hQ_mem e he))
              (fun w hw ↦ (hR'_w w hw).trans (hQ_w w).symm) (by omega)
              (d + 1) (by omega) (by omega) (by omega) (by omega) hQ_eq
      -- Case C: consecutive same-host arcs (`¬ DistinctConsecHosts C`).
      by_cases hC : DistinctConsecHosts C
      swap
      · rw [distinctConsecHosts_iff] at hC
        push Not at hC
        obtain ⟨i, hi, hidx_eq⟩ := hC
        let R := C.rotate i
        obtain ⟨hR_cl, hR_tr, hR_w, hR_mem⟩ := isClosedCurveCycle_rotate hcl i
        change IsClosedCurveCycle curve R at hR_cl
        change curveCycleTrace curve R = _ at hR_tr
        change ∀ z, curveCycleWind curve R z = _ at hR_w
        change ∀ e ∈ R, _ at hR_mem
        have hR_len : R.length = C.length := List.length_rotate C i
        have hR_A : NoRepVert curve R := noRepVert_rotate hA i
        rcases R_eq : R with _ | ⟨e₀, _ | ⟨e₁, rest⟩⟩
        · have : R.length = 0 := by rw [R_eq]; rfl
          omega
        · have : R.length = 1 := by rw [R_eq]; rfl
          omega
        have hrest_ne : rest ≠ [] := by
          intro hnil; rw [R_eq, hnil] at hR_len; simp at hR_len; omega
        have he_idx : e₀.idx = e₁.idx := by
          have h0 : R[0]'(by omega) = C[i]'hi := by
            dsimp only [R]; rw [List.getElem_rotate]; simp [Nat.mod_eq_of_lt hi]
          have h1' : R[1]'(by omega) = C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
            dsimp only [R]; rw [List.getElem_rotate]; congr 1; rw [add_comm]
          have ha0 : R[0]'(by omega) = e₀ := by simp [R_eq]
          have ha1 : R[1]'(by omega) = e₁ := by simp [R_eq]
          rw [← ha0, ← ha1, h0, h1']; exact hidx_eq
        have he_link : e₀.dst curve = e₁.src curve := by
          have h := isClosedCurveCycle_link hR_cl 0 (by omega)
          simp only [zero_add, Nat.mod_eq_of_lt (show 1 < R.length by omega)] at h
          simp only [R_eq, List.getElem_cons_zero, List.getElem_cons_succ] at h
          exact h
        rcases merge_same_host curve he_idx he_link with ⟨hcancel, _⟩ |
            ⟨eM, heM_idx, heM_src, heM_dst, heM_sub, heM_wind⟩
        · -- `e₀.src = e₁.dst = R[2].src`, contradicting `hR_A`!
          exfalso
          have hlink12 := isClosedCurveCycle_link hR_cl 1 (by omega)
          simp only [Nat.mod_eq_of_lt (show 1 + 1 < R.length by omega)] at hlink12
          simp only [R_eq, List.getElem_cons_succ, List.getElem_cons_zero] at hlink12
          have hsame : (R[0]'(by omega)).src curve = (R[2]'(by omega)).src curve := by
            simp only [R_eq, List.getElem_cons_zero, List.getElem_cons_succ]
            exact hcancel.trans hlink12
          have hinj := List.nodup_iff_injective_getElem.mp ((noRepVert_iff _ _).mp hR_A)
          have hfin := hinj (a₁ := ⟨0, by simp; omega⟩) (a₂ := ⟨2, by simp; omega⟩)
            (by simpa using hsame)
          have h02 : (0 : ℕ) = 2 := congrArg Fin.val hfin
          omega
        · -- Replace `e₀ :: e₁ :: rest` by shorter closed cycle `R' = eM :: rest` (`m - 1 < m`).
          let R' : List (CurveSubarc ι) := eM :: rest
          have hR'_len : R'.length = m - 1 := by
            have : (e₀ :: e₁ :: rest).length = m := by rw [← R_eq, hR_len, hlen]
            simp [R'] at this ⊢; omega
          have hR'_cl : IsClosedCurveCycle curve R' := by
            rw [isClosedCurveCycle_iff]; refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
            · rw [isCurveChain_iff]; intro k hk
              have hk' : k + 1 < R'.length := by simpa using hk
              simp only [List.getElem_map, CurveSubarc.gamma_one_eq_dst,
                CurveSubarc.gamma_zero_eq_src]
              rcases k with _ | k'
              · have h := isClosedCurveCycle_link hR_cl 1 (by omega)
                simp only [Nat.mod_eq_of_lt (show 1 + 1 < R.length by omega)] at h
                simp only [R_eq, List.getElem_cons_succ, List.getElem_cons_zero] at h
                simp only [R', List.getElem_cons_zero, List.getElem_cons_succ]
                exact heM_dst.trans h
              · have h := isClosedCurveCycle_link hR_cl (k' + 2) (by omega)
                simp only [Nat.mod_eq_of_lt (show k' + 2 + 1 < R.length by omega)] at h
                simpa [R', R_eq] using h
            · intro _
              have h := hR_cl.close (by omega)
              rcases hrest_eq : rest with _ | ⟨c, cs⟩
              · exact absurd hrest_eq hrest_ne
              have hlen1 : R'.length - 1 = cs.length + 1 := by simp [R', hrest_eq]
              have hlen2 : R.length - 1 = cs.length + 2 := by rw [R_eq, hrest_eq]; simp
              simp only [hlen1]
              simp only [R', hrest_eq, List.getElem_cons_succ, List.getElem_cons_zero]
              simp only [hlen2] at h
              simp only [R_eq, hrest_eq, List.getElem_cons_succ, List.getElem_cons_zero] at h
              rw [heM_src]; exact h
          have hR'_mem : ∀ e ∈ R', e.idx ∈ 𝒪 := fun e he ↦ by
            rcases List.mem_cons.mp he with rfl | he'
            · exact heM_idx ▸ hC_mem e₀ (hR_mem e₀ (by rw [R_eq]; simp))
            · exact hC_mem e (hR_mem e (by rw [R_eq]; simp [he']))
          have hR'_tr : curveCycleTrace curve R' ⊆ curveCycleTrace curve C := fun z hz ↦ by
            rw [← hR_tr]
            obtain ⟨e, he, hze⟩ := mem_curveCycleTrace_iff.mp hz
            rcases List.mem_cons.mp he with rfl | he'
            · rcases heM_sub hze with h0 | h1'
              · exact mem_curveCycleTrace_iff.mpr ⟨e₀, by rw [R_eq]; simp, h0⟩
              · exact mem_curveCycleTrace_iff.mpr ⟨e₁, by rw [R_eq]; simp, h1'⟩
            · exact mem_curveCycleTrace_iff.mpr ⟨e, by rw [R_eq]; simp [he'], hze⟩
          obtain ⟨Ps, h1, h2', h3, h4, h5⟩ := ih (m - 1) (by omega) R' hR'_len hR'_mem hR'_cl
          refine ⟨Ps, h1, fun P hP ↦ (h2' P hP).trans hR'_tr, fun P hP e he ↦ ?_,
            fun z hz ↦ ?_, ?_⟩
          · obtain ⟨e', he', heq⟩ := List.mem_map.mp (h3 P hP e he)
            rcases List.mem_cons.mp he' with rfl | he''
            · exact List.mem_map.mpr ⟨e₀, hR_mem e₀ (by rw [R_eq]; simp), heM_idx.symm.trans heq⟩
            · exact List.mem_map.mpr ⟨e', hR_mem e' (by rw [R_eq]; simp [he'']), heq⟩
          · have hzR : z ∉ curveCycleTrace curve R := by rwa [hR_tr]
            have hz0 : z ∉ (e₀.toPlanarCurve curve).toSet := fun h ↦
              hzR (mem_curveCycleTrace_iff.mpr ⟨e₀, by rw [R_eq]; simp, h⟩)
            have hz1 : z ∉ (e₁.toPlanarCurve curve).toSet := fun h ↦
              hzR (mem_curveCycleTrace_iff.mpr ⟨e₁, by rw [R_eq]; simp, h⟩)
            have hzR' : z ∉ curveCycleTrace curve R' := fun h ↦ hz (hR'_tr h)
            rw [← hR_w z, ← h4 z hzR']
            have hR_eq' : curveCycleWind curve R z =
                arcIntWind (e₀.toPlanarCurve curve).gamma 0 1 z +
                arcIntWind (e₁.toPlanarCurve curve).gamma 0 1 z +
                curveCycleWind curve rest z := by
              rw [R_eq]; simp only [curveCycleWind_cons]; ring
            have hR'_eq' : curveCycleWind curve R' z =
                arcIntWind (eM.toPlanarCurve curve).gamma 0 1 z +
                curveCycleWind curve rest z := by
              dsimp only [R']; simp only [curveCycleWind_cons]
            rw [hR_eq', hR'_eq', heM_wind z hz0 hz1]
          · rw [hR'_len] at h5
            exact h5.trans (curveUnwindBound_mono (by omega) (by omega))
      -- Case D: all vertices distinct, non-consecutive arcs disjoint, consecutive hosts distinct.
      obtain ⟨Ps, h1, h2', h3, h4, h5⟩ := unwind_caseD hpw (C.length * s) C (by omega) hC_mem hcl
        hA hB hC (consecExcess_le hpw hC_mem hC)
      refine ⟨Ps, h1, h2', h3, h4, h5.trans ?_⟩
      have hlen3 : 3 ≤ C.length := by omega
      rw [curveUnwindBound_of_three_le s hlen3]
      split_ifs with hc
      · rw [hc]; omega
      · have hm4 : 4 ≤ C.length := by omega
        have h6 : 6 ≤ 3 * C.length := by omega
        zify [h6]
        nlinarith
  exact hstrong C.length C rfl hC_mem hcl

end CurveUnwindingProof

end Papers.arxiv_2402_17322
