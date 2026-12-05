module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Karol Węgrzycki,
   "Space-Efficient Algorithm for Integer Programming with Few Constraints", arXiv:2409.03681,
   https://arxiv.org/abs/2409.03681. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_03681/README.md.
-/

public import Papers.arxiv_2409_03681.KannanLLLCore
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Babai Nearest-Plane and Depth-Independent Sublattice Normalization

Correctness proofs for `babaiResidualList` and `normalizeSubLattice` built on top of
`Papers.arxiv_2409_03681.KannanLLLCore`.

## Main results

* `Papers.arxiv_2409_03681.babaiResidualList_spec`
* `Papers.arxiv_2409_03681.normalizeSubLattice_spec`
-/

public section

namespace Papers.arxiv_2409_03681

open InnerProductSpace Cslib.Algorithms.LatticeReduction Cslib.LinearAlgebra
open scoped BigOperators

section CorrectnessProofs

/-! ### Correctness of `babaiResidualList` and `normalizeSubLattice` -/

/-- Exact specification of `babaiResidualList`: on linearly independent rows `B`, returns
`r = t - y` where `y ∈ span_ℤ(B)` and `IsNearestPlane (realRowsOfList n m B) t y`. -/
theorem babaiResidualList_spec {n m : ℕ} (B : List (List ℤ)) (t : List ℤ)
    (hli : LinearIndependent ℝ (realRowsOfList n m B)) :
    let r := babaiResidualList n m B t
    r.length = m ∧
    (∃ e : Fin n → ℤ,
      (fun k : Fin m ↦ t.getD k.val 0 - r.getD k.val 0) =
        ∑ i : Fin n, e i • intRowsOfList n m B i) ∧
    IsNearestPlane (realRowsOfList n m B)
      (intToEuclidean fun k : Fin m ↦ t.getD k.val 0)
      (intToEuclidean fun k : Fin m ↦ t.getD k.val 0 - r.getD k.val 0) := by
  set B₀ := normIntMat n m B
  obtain ⟨h0len, h0rlen⟩ := normIntMat_dims n m B
  set t₀ : List ℤ := (List.range m).map fun k ↦ t.getD k 0
  have ht0_len : t₀.length = m := by simp [t₀]
  have h0li : LinearIndependent ℝ (realRowsOfList n m B₀) := by
    rw [realRowsOfList_normIntMat]; exact hli
  set G := gsList n m B₀
  have hG : ∀ j : Fin n,
      ratToEuclidean (fun c : Fin m ↦ (G.getD j.val []).getD c.val 0) =
        gramSchmidt ℝ (realRowsOfList n m B₀) j := gsList_spec h0li
  set E := max (lllOutCap n m B₀) (listMaxEntryBits [t₀] + m + 2)
  set cap := babaiCap n m B t
  have hcap_ge : (2 * n + 2) * (E + 2) < cap := by
    dsimp only [cap, E, B₀, t₀]; rw [babaiCap_eq]; omega
  set logM := m + 2 * listMaxEntryBits B₀ + 1
  set M : ℝ := (2 : ℝ) ^ logM
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have h0norm : ∀ i : Fin n, ‖realRowsOfList n m B₀ i‖ ^ 2 ≤ M :=
    norm_sq_le_two_pow_of_listMaxEntryBits h0len h0rlen
  have h0pot : potential (realRowsOfList n m B₀) ≤ M ^ (n * n) :=
    (potential_le h0norm).trans (pow_le_pow_right₀ hM1
      ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))))
  have h0dn : gramPrefixDet (realRowsOfList n m B₀) n ≤ M ^ n := gramPrefixDet_le h0norm le_rfl
  have hgs_lowE : ∀ j : Fin n,
      1 / (2 : ℝ) ^ E ≤ ‖gramSchmidt ℝ (realRowsOfList n m B₀) j‖ ^ 2 := fun j ↦ by
    have hb := (norm_sq_gramSchmidt_bounds h0li (hasIntegralGram_realRowsOfList n m B₀) hM1
      h0pot h0dn j).1
    have hpow : M ^ (n * n) ≤ (2 : ℝ) ^ E := by
      dsimp only [M, logM]
      rw [← pow_mul, mul_comm (m + 2 * listMaxEntryBits B₀ + 1)]
      have hle_exp : n * n * (m + 2 * listMaxEntryBits B₀ + 1) ≤ lllOutCap n m B₀ := by
        rw [lllOutCap_eq]
        have := Nat.mul_le_mul_right (m + 2 * listMaxEntryBits B₀ + 1) (Nat.le_add_right (n * n) n)
        omega
      exact pow_le_pow_right₀ (by norm_num) (hle_exp.trans (le_max_left _ _))
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hpow).trans hb
  have hnorm_B_E : ∀ i : Fin n, ‖realRowsOfList n m B₀ i‖ ≤ (2 : ℝ) ^ E := fun i ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · exact absurd i.isLt (Nat.not_lt_zero _)
    have hsq : ‖realRowsOfList n m B₀ i‖ ^ 2 ≤ ((2 : ℝ) ^ E) ^ 2 := by
      have h1 : M ≤ (2 : ℝ) ^ E := by
        dsimp only [M, logM]
        have hle_exp : m + 2 * listMaxEntryBits B₀ + 1 ≤ lllOutCap n m B₀ := by
          rw [lllOutCap_eq]
          have hpos : 1 ≤ n * n + n := by omega
          have := Nat.mul_le_mul_right (m + 2 * listMaxEntryBits B₀ + 1) hpos
          omega
        exact pow_le_pow_right₀ (by norm_num) (hle_exp.trans (le_max_left _ _))
      have h2 : (2 : ℝ) ^ E ≤ ((2 : ℝ) ^ E) ^ 2 :=
        le_self_pow₀ (one_le_pow₀ (by norm_num)) two_ne_zero
      exact (h0norm i).trans (h1.trans h2)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have ht0_normE : ‖intToEuclidean fun k : Fin m ↦ t₀.getD k.val 0‖ ≤ (2 : ℝ) ^ E := by
    have h1 := norm_sq_le_two_pow_of_listMaxEntryBits (n := 1) (m := m) (B := [t₀])
      rfl (fun r hr ↦ by simp only [List.mem_singleton] at hr; subst hr; exact ht0_len) 0
    have hsq : ‖intToEuclidean fun k : Fin m ↦ t₀.getD k.val 0‖ ^ 2 ≤ ((2 : ℝ) ^ E) ^ 2 := by
      have hpow : (2 : ℝ) ^ (m + 2 * listMaxEntryBits [t₀] + 1) ≤ (2 : ℝ) ^ (2 * E) :=
        pow_le_pow_right₀ (by norm_num) (by
          have : listMaxEntryBits [t₀] + m + 2 ≤ E := le_max_right _ _
          omega)
      have h2E : (2 : ℝ) ^ (2 * E) = ((2 : ℝ) ^ E) ^ 2 := by rw [mul_comm, pow_mul]
      rw [← h2E]
      have h1' : ‖intToEuclidean fun k : Fin m ↦ t₀.getD k.val 0‖ ^ 2 ≤
          (2 : ℝ) ^ (m + 2 * listMaxEntryBits [t₀] + 1) := h1
      exact h1'.trans hpow
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  -- Inductive proof over `s = 0, …, n` processing indices `j = n - 1, …, n - s`.
  have hind : ∀ s ≤ n,
      let rs := (List.range s).foldl (fun acc u ↦ babaiStep m cap G B₀ acc (n - 1 - u)) t₀
      rs.length = m ∧
      (∃ e : Fin n → ℤ,
        (∀ i : Fin n, i.val < n - s → e i = 0) ∧
        (fun k : Fin m ↦ t₀.getD k.val 0 - rs.getD k.val 0) =
          ∑ i : Fin n, e i • intRowsOfList n m B₀ i) ∧
      (∀ j : Fin n, n - s ≤ j.val →
        |inner ℝ (gramSchmidt ℝ (realRowsOfList n m B₀) j)
          (intToEuclidean fun k : Fin m ↦ rs.getD k.val 0)| ≤
          ‖gramSchmidt ℝ (realRowsOfList n m B₀) j‖ ^ 2 / 2) ∧
      ‖intToEuclidean fun k : Fin m ↦ rs.getD k.val 0‖ ≤ (2 : ℝ) ^ (E + s * (2 * E + 2)) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨ht0_len, ⟨0, fun _ _ ↦ rfl, by ext k; simp⟩, fun j hj ↦ by omega,
        by simpa using ht0_normE⟩
    | succ u ih =>
      intro hu_le
      obtain ⟨hulen, ⟨e, he0, he_eq⟩, hinner_u, hnorm_u⟩ := ih (Nat.le_of_succ_le hu_le)
      set ru := (List.range u).foldl (fun acc s' ↦ babaiStep m cap G B₀ acc (n - 1 - s')) t₀
      have hfold : (List.range (u + 1)).foldl
          (fun acc s' ↦ babaiStep m cap G B₀ acc (n - 1 - s')) t₀ =
          babaiStep m cap G B₀ ru (n - 1 - u) := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hfold]
      set jFin : Fin n := ⟨n - 1 - u, by omega⟩
      set gj := G.getD jFin.val []
      set bj := B₀.getD jFin.val []
      set denom := ratDotList m gj gj
      have hgj_eq : ratToEuclidean (fun c : Fin m ↦ gj.getD c.val 0) =
          gramSchmidt ℝ (realRowsOfList n m B₀) jFin := hG jFin
      have hgj_ne0 : gramSchmidt ℝ (realRowsOfList n m B₀) jFin ≠ 0 :=
        gramSchmidt_ne_zero jFin h0li
      have hdenomR : (denom : ℝ) = ‖gramSchmidt ℝ (realRowsOfList n m B₀) jFin‖ ^ 2 := by
        dsimp only [denom]; rw [ratDotList_eq_dotProduct, ← norm_sq_ratToEuclidean, hgj_eq]
      have hdenom_ne : denom ≠ 0 := by
        intro h0
        have h0R : ‖gramSchmidt ℝ (realRowsOfList n m B₀) jFin‖ ^ 2 = 0 := by
          rw [← hdenomR, h0, Rat.cast_zero]
        exact hgj_ne0 (norm_eq_zero.mp (sq_eq_zero_iff.mp h0R))
      set μQ : ℚ := ratDotList m gj (ru.map (Int.cast : ℤ → ℚ)) / denom
      have hμR : (μQ : ℝ) =
          inner ℝ (gramSchmidt ℝ (realRowsOfList n m B₀) jFin)
            (intToEuclidean fun k : Fin m ↦ ru.getD k.val 0) /
          ‖gramSchmidt ℝ (realRowsOfList n m B₀) jFin‖ ^ 2 := by
        dsimp only [μQ]
        rw [Rat.cast_div, hdenomR, ratDotList_eq_dotProduct]
        congr 1
        have hdot : dotProduct (fun c : Fin m ↦ gj.getD c.val 0)
            (fun c : Fin m ↦ (ru.map (Int.cast : ℤ → ℚ)).getD c.val 0) =
            dotProduct (fun c : Fin m ↦ gj.getD c.val 0)
              (fun c : Fin m ↦ (ru.getD c.val 0 : ℚ)) :=
          Finset.sum_congr rfl fun c _ ↦ by
            have hc : c.val < ru.length := by omega
            dsimp only
            rw [List.getD_eq_getElem (ru.map (Int.cast : ℤ → ℚ)) 0
                (by rw [List.length_map]; exact hc),
              List.getElem_map, ← List.getD_eq_getElem ru 0 hc]
        rw [hdot, ← inner_ratToEuclidean, hgj_eq, ← intToEuclidean_eq_ratToEuclidean]
      set c : ℤ := ratRound μQ
      set ru' : List ℤ := (List.range m).map fun k ↦ ru.getD k 0 - c * bj.getD k 0
      have hru'_len : ru'.length = m := by simp [ru']
      have hru'_vec : intToEuclidean (fun k : Fin m ↦ ru'.getD k.val 0) =
          intToEuclidean (fun k : Fin m ↦ ru.getD k.val 0) - c • realRowsOfList n m B₀ jFin := by
        rw [realRowsOfList_apply, ← map_zsmul, ← map_sub]
        congr 1; funext k
        dsimp only [ru']
        rw [getD_map_range_kl m _ k.val 0 k.isLt]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rfl
      have hc_abs : |(c : ℝ)| ≤ (2 : ℝ) ^ (E + u * (2 * E + 2)) * (2 : ℝ) ^ E + 1 := by
        have hround := abs_sub_ratRound_le μQ
        have hμ_abs : |(μQ : ℝ)| ≤ (2 : ℝ) ^ (E + u * (2 * E + 2)) * (2 : ℝ) ^ E := by
          rw [hμR, abs_div,
            abs_of_nonneg (sq_nonneg ‖gramSchmidt ℝ (realRowsOfList n m B₀) jFin‖)]
          have hnorm_pos : 0 < ‖gramSchmidt ℝ (realRowsOfList n m B₀) jFin‖ :=
            norm_pos_iff.mpr hgj_ne0
          have hcs := abs_real_inner_le_norm (gramSchmidt ℝ (realRowsOfList n m B₀) jFin)
            (intToEuclidean fun k : Fin m ↦ ru.getD k.val 0)
          have hdiv_le : |inner ℝ (gramSchmidt ℝ (realRowsOfList n m B₀) jFin)
              (intToEuclidean fun k : Fin m ↦ ru.getD k.val 0)| /
              ‖gramSchmidt ℝ (realRowsOfList n m B₀) jFin‖ ^ 2 ≤
              ‖intToEuclidean fun k : Fin m ↦ ru.getD k.val 0‖ /
                ‖gramSchmidt ℝ (realRowsOfList n m B₀) jFin‖ := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hnorm_pos) hnorm_pos]; nlinarith
          have hinv : 1 / ‖gramSchmidt ℝ (realRowsOfList n m B₀) jFin‖ ≤ (2 : ℝ) ^ E := by
            have h1 : 1 ≤ (2 : ℝ) ^ E * ‖gramSchmidt ℝ (realRowsOfList n m B₀) jFin‖ ^ 2 := by
              linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ E)).mp (hgs_lowE jFin)]
            have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ E := one_le_pow₀ (by norm_num)
            have hsq : 1 ≤ ((2 : ℝ) ^ E * ‖gramSchmidt ℝ (realRowsOfList n m B₀) jFin‖) ^ 2 := by
              have : ((2 : ℝ) ^ E * ‖gramSchmidt ℝ (realRowsOfList n m B₀) jFin‖) ^ 2 =
                  (2 : ℝ) ^ E * ((2 : ℝ) ^ E * ‖gramSchmidt ℝ (realRowsOfList n m B₀) jFin‖ ^ 2) :=
                by ring
              nlinarith
            have h3 : 1 ≤ (2 : ℝ) ^ E * ‖gramSchmidt ℝ (realRowsOfList n m B₀) jFin‖ := by
              nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ E) hnorm_pos.le]
            exact (div_le_iff₀ hnorm_pos).mpr (by linarith)
          calc _ ≤ ‖intToEuclidean fun k : Fin m ↦ ru.getD k.val 0‖ *
                (1 / ‖gramSchmidt ℝ (realRowsOfList n m B₀) jFin‖) := by
                rw [mul_one_div]; exact hdiv_le
            _ ≤ (2 : ℝ) ^ (E + u * (2 * E + 2)) * (2 : ℝ) ^ E :=
                mul_le_mul hnorm_u hinv (by positivity) (by positivity)
        have htri : |(c : ℝ)| ≤ |(μQ : ℝ)| + |(μQ : ℝ) - (c : ℝ)| := by
          have := abs_sub_le (c : ℝ) (μQ : ℝ) 0
          rw [sub_zero, sub_zero, abs_sub_comm, add_comm] at this; exact this
        linarith
      have hru'_norm : ‖intToEuclidean fun k : Fin m ↦ ru'.getD k.val 0‖ ≤
          (2 : ℝ) ^ (E + (u + 1) * (2 * E + 2)) := by
        rw [hru'_vec]
        have hstep := calc ‖intToEuclidean (fun k : Fin m ↦ ru.getD k.val 0) -
              c • realRowsOfList n m B₀ jFin‖
            ≤ ‖intToEuclidean fun k : Fin m ↦ ru.getD k.val 0‖ +
                ‖c • realRowsOfList n m B₀ jFin‖ := norm_sub_le _ _
          _ = ‖intToEuclidean fun k : Fin m ↦ ru.getD k.val 0‖ +
                |(c : ℝ)| * ‖realRowsOfList n m B₀ jFin‖ := by
              rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs]
          _ ≤ (2 : ℝ) ^ (E + u * (2 * E + 2)) +
              ((2 : ℝ) ^ (E + u * (2 * E + 2)) * (2 : ℝ) ^ E + 1) * (2 : ℝ) ^ E :=
              add_le_add hnorm_u
                (mul_le_mul hc_abs (hnorm_B_E jFin) (norm_nonneg _) (by positivity))
        have h1' : (2 : ℝ) ^ (E + u * (2 * E + 2)) ≤
            (2 : ℝ) ^ (E + u * (2 * E + 2)) * (2 : ℝ) ^ (2 * E) :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
        have h2' : (2 : ℝ) ^ E ≤ (2 : ℝ) ^ (E + u * (2 * E + 2)) * (2 : ℝ) ^ (2 * E) :=
          (pow_le_pow_right₀ (by norm_num) (by omega)).trans h1'
        have hmul' : (2 : ℝ) ^ (E + u * (2 * E + 2)) * (2 : ℝ) ^ E * (2 : ℝ) ^ E =
            (2 : ℝ) ^ (E + u * (2 * E + 2)) * (2 : ℝ) ^ (2 * E) := by
          rw [mul_assoc, ← pow_add, show E + E = 2 * E by omega]
        have hpow' : (2 : ℝ) ^ (E + (u + 1) * (2 * E + 2)) =
            4 * ((2 : ℝ) ^ (E + u * (2 * E + 2)) * (2 : ℝ) ^ (2 * E)) := by
          have hexp : E + (u + 1) * (2 * E + 2) = 2 + ((E + u * (2 * E + 2)) + 2 * E) := by ring
          rw [hexp, pow_add, pow_add]; norm_num
        have hexp2 : ((2 : ℝ) ^ (E + u * (2 * E + 2)) * (2 : ℝ) ^ E + 1) * (2 : ℝ) ^ E =
            (2 : ℝ) ^ (E + u * (2 * E + 2)) * (2 : ℝ) ^ (2 * E) + (2 : ℝ) ^ E := by
          rw [add_mul, one_mul, hmul']
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (E + u * (2 * E + 2)) * (2 : ℝ) ^ (2 * E) := by positivity
        linarith
      have hguard : rowWithinBits cap ru' = true := by
        refine rowWithinBits_of_norm_sq_lt hru'_len ?_
        have hlt_exp : E + (u + 1) * (2 * E + 2) < cap := by
          have hu_n : u + 1 ≤ n := hu_le
          have := Nat.mul_le_mul_right (2 * E + 2) hu_n
          nlinarith
        have hlt : ‖intToEuclidean fun k : Fin m ↦ ru'.getD k.val 0‖ < (2 : ℝ) ^ cap :=
          hru'_norm.trans_lt (pow_lt_pow_right₀ (by norm_num) hlt_exp)
        have hpow : (2 : ℝ) ^ (2 * cap) = ((2 : ℝ) ^ cap) ^ 2 := by rw [mul_comm, pow_mul]
        rw [hpow]
        exact pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
      have hstep_eq : babaiStep m cap G B₀ ru (n - 1 - u) = ru' :=
        babaiStep_of_denom_ne_zero hdenom_ne hguard
      rw [hstep_eq]
      refine ⟨hru'_len, ⟨Function.update e jFin c, fun i hi ↦ ?_, ?_⟩, fun l hl ↦ ?_, hru'_norm⟩
      · rw [Function.update_of_ne (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp only [jFin]; omega)))]
        exact he0 i (by omega)
      · funext k
        have hdiff : t₀.getD k.val 0 - ru'.getD k.val 0 =
            (t₀.getD k.val 0 - ru.getD k.val 0) + c * intRowsOfList n m B₀ jFin k := by
          dsimp only [ru']
          rw [getD_map_range_kl m (fun c' ↦ ru.getD c' 0 - c * bj.getD c' 0) k.val 0 k.isLt]
          simp only [bj, intRowsOfList_apply]; ring
        rw [hdiff, congrFun he_eq k]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.add_sum_erase _ (fun i ↦ Function.update e jFin c i * intRowsOfList n m B₀ i k)
            (Finset.mem_univ jFin), Function.update_self,
          ← Finset.add_sum_erase _ (fun i ↦ e i * intRowsOfList n m B₀ i k) (Finset.mem_univ jFin),
          he0 jFin (by dsimp only [jFin]; omega), zero_mul, zero_add, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      · rw [hru'_vec, inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_right]
        rcases (show jFin.val = l.val ∨ jFin.val < l.val by dsimp only [jFin]; omega) with heq | hlt
        · have : l = jFin := Fin.ext heq.symm; subst this
          rw [inner_gramSchmidt_self_right]
          simp only [RCLike.ofReal_real_eq_id, id_eq]
          have hN : 0 < ‖gramSchmidt ℝ (realRowsOfList n m B₀) jFin‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.mpr hgj_ne0)
          have hround := abs_sub_ratRound_le μQ
          rw [hμR] at hround
          have hfac : inner ℝ (gramSchmidt ℝ (realRowsOfList n m B₀) jFin)
                (intToEuclidean fun k : Fin m ↦ ru.getD k.val 0) -
              (c : ℝ) * ‖gramSchmidt ℝ (realRowsOfList n m B₀) jFin‖ ^ 2 =
              (inner ℝ (gramSchmidt ℝ (realRowsOfList n m B₀) jFin)
                  (intToEuclidean fun k : Fin m ↦ ru.getD k.val 0) /
                ‖gramSchmidt ℝ (realRowsOfList n m B₀) jFin‖ ^ 2 - (c : ℝ)) *
              ‖gramSchmidt ℝ (realRowsOfList n m B₀) jFin‖ ^ 2 := by
            field_simp [hN.ne']
          rw [hfac, abs_mul, abs_of_pos hN]
          nlinarith
        · have hlt' : jFin < l := Fin.mk_lt_mk.mpr hlt
          rw [gramSchmidt_inv_triangular ℝ (realRowsOfList n m B₀) hlt', mul_zero, sub_zero]
          exact hinner_u l (by dsimp only [jFin] at hlt; omega)
  obtain ⟨hrlen, ⟨e, _, he_eq⟩, hinner, _⟩ := hind n le_rfl
  have ht0_get : ∀ k : Fin m, t₀.getD k.val 0 = t.getD k.val 0 := fun k ↦
    getD_map_range_kl m _ k.val 0 k.isLt
  have he_eq' : (fun k : Fin m ↦ t.getD k.val 0 - (babaiResidualList n m B t).getD k.val 0) =
      ∑ i : Fin n, e i • intRowsOfList n m B i := by
    funext k
    have h1 := congrFun he_eq k
    rw [ht0_get k] at h1
    change t.getD k.val 0 -
        ((List.range n).foldl (fun acc s ↦ babaiStep m cap G B₀ acc (n - 1 - s)) t₀).getD k.val 0 =
      (∑ i : Fin n, e i • intRowsOfList n m B i) k
    have hrows : intRowsOfList n m B₀ = intRowsOfList n m B := intRowsOfList_normIntMat n m B
    rwa [hrows] at h1
  refine ⟨hrlen, ⟨e, he_eq'⟩, ⟨?_, fun j ↦ ?_⟩⟩
  · rw [he_eq', map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · have hsub : intToEuclidean (fun k : Fin m ↦ t.getD k.val 0) -
        intToEuclidean (fun k : Fin m ↦ t.getD k.val 0 - (babaiResidualList n m B t).getD k.val 0) =
        intToEuclidean (fun k : Fin m ↦ (babaiResidualList n m B t).getD k.val 0) := by
      rw [← map_sub]; congr 1; funext k; simp
    rw [hsub]
    have h1 := hinner j (by omega)
    rwa [realRowsOfList_normIntMat] at h1

/-- Exact specification of `normalizeSubLattice`: preserves `[-B_box, B_box]^n` integer points,
preserves linear independence, and guarantees uniform depth-independent entry bounds. -/
theorem normalizeSubLattice_spec {n B_box : ℕ} (x₀ : List ℤ) (B : List (List ℤ))
    (hli : LinearIndependent ℝ (realRowsOfList B.length n B)) :
    let affSet := fun (x : List ℤ) (M : List (List ℤ)) ↦
      { z : Fin n → ℤ | (∀ k : Fin n, |z k| ≤ (B_box : ℤ)) ∧
        (z - fun k : Fin n ↦ x.getD k.val 0) ∈
          Submodule.span ℤ (Set.range (intRowsOfList M.length n M)) }
    match normalizeSubLattice n B_box x₀ B with
    | none => affSet x₀ B = ∅
    | some (x₀', B₂) =>
      x₀'.length = n ∧ B₂.length ≤ B.length ∧ (∀ r ∈ B₂, r.length = n) ∧
      LinearIndependent ℝ (realRowsOfList B₂.length n B₂) ∧
      affSet x₀' B₂ = affSet x₀ B ∧
      (∀ k : Fin n, |x₀'.getD k.val 0| ≤ ((2 ^ n * (n * B_box + 1) : ℕ) : ℤ)) ∧
      (∀ (i : Fin B₂.length) (k : Fin n),
        |intRowsOfList B₂.length n B₂ i k| ≤ ((2 ^ (n + 2) * (n + 1) * (B_box + 1) : ℕ) : ℤ)) := by
  set d := B.length
  set B₁ := lllListFrom d n B 0
  set G₁ := gsList d n B₁
  set x₀' := babaiResidualList d n B₁ x₀
  have hlll := lllListFrom_spec (n := d) (m := n) B 0 hli
  change B₁.length = d ∧ (∀ r ∈ B₁, r.length = n) ∧
    LinearIndependent ℝ (realRowsOfList d n B₁) ∧
    Submodule.span ℤ (Set.range (intRowsOfList d n B₁)) =
      Submodule.span ℤ (Set.range (intRowsOfList d n B)) ∧
    (∀ i : Fin d, i.val < 0 → intRowsOfList d n B₁ i = intRowsOfList d n B i) ∧
    (∀ i j : Fin d, 0 ≤ i.val → j < i →
      |gramSchmidtCoeff ℝ (realRowsOfList d n B₁) i j| ≤ 1 / 2) ∧
    (∀ i j : Fin d, 0 ≤ i.val → j.val = i.val + 1 →
      ExchangeCondAt (3 / 4) (realRowsOfList d n B₁) i j) at hlll
  obtain ⟨h1len, h1rlen, h1li, h1span, _, h1sred, h1ex⟩ := hlll
  have h1red : IsReduced (3 / 4) (realRowsOfList d n B₁) :=
    ⟨fun i j hji ↦ h1sred i j (Nat.zero_le _) hji, fun i j hij ↦ h1ex i j (Nat.zero_le _) hij⟩
  have hbab := babaiResidualList_spec (n := d) (m := n) B₁ x₀ h1li
  change x₀'.length = n ∧
    (∃ e : Fin d → ℤ,
      (fun k : Fin n ↦ x₀.getD k.val 0 - x₀'.getD k.val 0) =
        ∑ i : Fin d, e i • intRowsOfList d n B₁ i) ∧
    IsNearestPlane (realRowsOfList d n B₁)
      (intToEuclidean fun k : Fin n ↦ x₀.getD k.val 0)
      (intToEuclidean fun k : Fin n ↦ x₀.getD k.val 0 - x₀'.getD k.val 0) at hbab
  obtain ⟨hx0len, ⟨eBab, heBab⟩, hnear⟩ := hbab
  have hG₁ : ∀ j : Fin d,
      ratToEuclidean (fun c : Fin n ↦ (G₁.getD j.val []).getD c.val 0) =
        gramSchmidt ℝ (realRowsOfList d n B₁) j := gsList_spec h1li
  set thresh : ℚ := ((4 * n * B_box * B_box : ℕ) : ℚ)
  -- Characterize the trailing drop count `kept`.
  set kept : ℕ := (List.range d).foldl
    (fun k t ↦
      let idx := d - 1 - t
      if decide (k = idx + 1) && decide (thresh < ratDotList n (G₁.getD idx []) (G₁.getD idx []))
      then idx else k)
    d
  have hind : ∀ t ≤ d,
      let kt := (List.range t).foldl
        (fun k u ↦
          let idx := d - 1 - u
          if decide (k = idx + 1) &&
              decide (thresh < ratDotList n (G₁.getD idx []) (G₁.getD idx []))
          then idx else k) d
      d - t ≤ kt ∧ kt ≤ d ∧
      (∀ s : Fin d, kt ≤ s.val →
        (4 * n * B_box * B_box : ℝ) < ‖gramSchmidt ℝ (realRowsOfList d n B₁) s‖ ^ 2) ∧
      (∀ hpos : d - t < kt, ∀ hlt : kt - 1 < d,
        ‖gramSchmidt ℝ (realRowsOfList d n B₁) ⟨kt - 1, hlt⟩‖ ^ 2 ≤
          (4 * n * B_box * B_box : ℝ)) := by
    intro t
    induction t with
    | zero =>
      intro _
      dsimp only [List.range_zero, List.foldl_nil]
      exact ⟨le_rfl, le_rfl, fun s hs ↦ by omega, fun h _ ↦ by omega⟩
    | succ u ih =>
      intro hu
      obtain ⟨h1, h2, h3, h4⟩ := ih (Nat.le_of_succ_le hu)
      set ku := (List.range u).foldl
        (fun k s' ↦
          let idx := d - 1 - s'
          if decide (k = idx + 1) &&
              decide (thresh < ratDotList n (G₁.getD idx []) (G₁.getD idx []))
          then idx else k) d
      have hfold : (List.range (u + 1)).foldl
          (fun k s' ↦
            let idx := d - 1 - s'
            if decide (k = idx + 1) &&
                decide (thresh < ratDotList n (G₁.getD idx []) (G₁.getD idx []))
            then idx else k) d =
          let idx := d - 1 - u
          if decide (ku = idx + 1) &&
              decide (thresh < ratDotList n (G₁.getD idx []) (G₁.getD idx []))
          then idx else ku := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hfold]
      set idx := d - 1 - u
      have hidx_lt : idx < d := by omega
      have hdotR : (ratDotList n (G₁.getD idx []) (G₁.getD idx []) : ℝ) =
          ‖gramSchmidt ℝ (realRowsOfList d n B₁) ⟨idx, hidx_lt⟩‖ ^ 2 := by
        rw [ratDotList_eq_dotProduct, ← norm_sq_ratToEuclidean, hG₁ ⟨idx, hidx_lt⟩]
      by_cases hcond : ku = idx + 1 ∧ thresh < ratDotList n (G₁.getD idx []) (G₁.getD idx [])
      · have hb : (decide (ku = idx + 1) &&
            decide (thresh < ratDotList n (G₁.getD idx []) (G₁.getD idx []))) = true := by
          rw [decide_eq_true hcond.1, decide_eq_true hcond.2]; rfl
        simp only [hb, ↓reduceIte]
        have hgtR : (4 * n * B_box * B_box : ℝ) <
            ‖gramSchmidt ℝ (realRowsOfList d n B₁) ⟨idx, hidx_lt⟩‖ ^ 2 := by
          rw [← hdotR]; exact_mod_cast hcond.2
        refine ⟨by omega, by omega, fun s hs ↦ ?_, fun h _ ↦ by omega⟩
        rcases (show s.val = idx ∨ idx + 1 ≤ s.val by omega) with heq | hge
        · have : s = ⟨idx, hidx_lt⟩ := Fin.ext heq; rw [this]; exact hgtR
        · exact h3 s (by omega)
      · have hb : (decide (ku = idx + 1) &&
            decide (thresh < ratDotList n (G₁.getD idx []) (G₁.getD idx []))) = false := by
          by_cases hku : ku = idx + 1
          · have hnot : ¬ thresh < ratDotList n (G₁.getD idx []) (G₁.getD idx []) :=
              fun hlt ↦ hcond ⟨hku, hlt⟩
            rw [decide_eq_true hku, decide_eq_false hnot]; rfl
          · rw [decide_eq_false hku]; rfl
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by omega, h2, h3, fun hgt hlt ↦ ?_⟩
        by_cases hku : ku = idx + 1
        · have hleQ : ratDotList n (G₁.getD idx []) (G₁.getD idx []) ≤ thresh :=
            not_lt.mp fun hlt' ↦ hcond ⟨hku, hlt'⟩
          have hleR : ‖gramSchmidt ℝ (realRowsOfList d n B₁) ⟨idx, hidx_lt⟩‖ ^ 2 ≤
              (4 * n * B_box * B_box : ℝ) := by
            rw [← hdotR]; exact_mod_cast hleQ
          have hfin : (⟨ku - 1, hlt⟩ : Fin d) = ⟨idx, hidx_lt⟩ := Fin.ext (by dsimp only; omega)
          rw [hfin]; exact hleR
        · exact h4 (by omega) hlt
  have hres := hind d le_rfl
  change d - d ≤ kept ∧ kept ≤ d ∧
    (∀ s : Fin d, kept ≤ s.val →
      (4 * n * B_box * B_box : ℝ) < ‖gramSchmidt ℝ (realRowsOfList d n B₁) s‖ ^ 2) ∧
    (∀ hpos : d - d < kept, ∀ hlt : kept - 1 < d,
      ‖gramSchmidt ℝ (realRowsOfList d n B₁) ⟨kept - 1, hlt⟩‖ ^ 2 ≤
        (4 * n * B_box * B_box : ℝ)) at hres
  obtain ⟨_, hkept_le, hkept_gt, hkept_last'⟩ := hres
  have hkept_last : ∀ hpos : 0 < kept,
      ‖gramSchmidt ℝ (realRowsOfList d n B₁) ⟨kept - 1, by omega⟩‖ ^ 2 ≤
        (4 * n * B_box * B_box : ℝ) := fun hpos ↦ hkept_last' (by omega) (by omega)
  set B₂ := B₁.take kept
  have h2len : B₂.length = kept := by simp [B₂, h1len, hkept_le]
  have h2rlen : ∀ r ∈ B₂, r.length = n := fun r hr ↦ h1rlen r (List.mem_of_mem_take hr)
  have h2rows : ∀ i : Fin B₂.length,
      intRowsOfList B₂.length n B₂ i = intRowsOfList d n B₁ ⟨i.val, by omega⟩ := fun i ↦ by
    funext k; rw [intRowsOfList_apply, intRowsOfList_apply]
    have hi2 : i.val < B₂.length := i.isLt
    have hi1 : i.val < B₁.length := by omega
    rw [List.getD_eq_getElem _ _ hi2, List.getD_eq_getElem _ _ hi1]
    simp [B₂]
  have h2real : realRowsOfList B₂.length n B₂ =
      realRowsOfList d n B₁ ∘ Fin.castLE (by omega : B₂.length ≤ d) := by
    funext i; simp only [realRowsOfList_apply, Function.comp_apply, h2rows i]; rfl
  have h2li : LinearIndependent ℝ (realRowsOfList B₂.length n B₂) := by
    rw [h2real]; exact h1li.comp _ (Fin.castLE_injective _)
  -- Show `x₀' - x₀ ∈ span_ℤ(B)` and every box point in `x₀' + span_ℤ(B₁)` lies in `x₀' +
  -- span_ℤ(B₂)`.
  have hx0_diff : (fun k : Fin n ↦ x₀.getD k.val 0 - x₀'.getD k.val 0) ∈
      Submodule.span ℤ (Set.range (intRowsOfList d n B₁)) := by
    rw [heBab]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have haff_eq : ∀ z : Fin n → ℤ, (∀ k : Fin n, |z k| ≤ (B_box : ℤ)) →
      ((z - fun k : Fin n ↦ x₀'.getD k.val 0) ∈
          Submodule.span ℤ (Set.range (intRowsOfList B₂.length n B₂)) ↔
        (z - fun k : Fin n ↦ x₀.getD k.val 0) ∈
          Submodule.span ℤ (Set.range (intRowsOfList d n B))) := by
    intro z hzbox
    rw [← h1span]
    have hshift : (z - fun k : Fin n ↦ x₀.getD k.val 0) ∈
        Submodule.span ℤ (Set.range (intRowsOfList d n B₁)) ↔
        (z - fun k : Fin n ↦ x₀'.getD k.val 0) ∈
        Submodule.span ℤ (Set.range (intRowsOfList d n B₁)) := by
      have hdecomp : (z - fun k : Fin n ↦ x₀'.getD k.val 0) =
          (z - fun k : Fin n ↦ x₀.getD k.val 0) +
            (fun k : Fin n ↦ x₀.getD k.val 0 - x₀'.getD k.val 0) := by
        ext k; simp
      rw [hdecomp]
      exact ⟨fun h ↦ add_mem h hx0_diff, fun h ↦ by
        have := sub_mem h hx0_diff; simpa using this⟩
    rw [hshift]
    constructor
    · intro hz2
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hz2
      rw [← hc]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      rw [h2rows i]; exact Submodule.subset_span ⟨⟨i.val, by omega⟩, rfl⟩
    · intro hz1
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hz1
      -- Prove `c s = 0` for all `s ≥ kept` by downward induction from `d - 1` down to `kept`!
      have hc_zero : ∀ s : Fin d, kept ≤ s.val → c s = 0 := by
        have hdown : ∀ t ≤ d - kept, ∀ s : Fin d, d - t ≤ s.val → c s = 0 := by
          intro t
          induction t with
          | zero => intro _ s hs; omega
          | succ u ih =>
            intro hu s hs
            by_cases hgt : d - u ≤ s.val
            · exact ih (Nat.le_of_succ_le hu) s hgt
            · have hs_eq : s.val = d - (u + 1) := by omega
              have habove : ∀ j : Fin d, s < j → c j = 0 := fun j hj ↦
                ih (Nat.le_of_succ_le hu) j (by have := Fin.lt_def.mp hj; omega)
              have hgs_gt := hkept_gt s (by omega)
              have hgs_pos : 0 < ‖gramSchmidt ℝ (realRowsOfList d n B₁) s‖ :=
                norm_pos_iff.mpr (gramSchmidt_ne_zero s h1li)
              have hz_norm : ‖intToEuclidean z‖ ^ 2 ≤ (n * B_box * B_box : ℝ) := by
                rw [norm_sq_intToEuclidean, dotProduct]
                have hsumZ : ∑ k : Fin n, z k * z k ≤ ((n * B_box * B_box : ℕ) : ℤ) := by
                  calc ∑ k : Fin n, z k * z k
                      ≤ ∑ _k : Fin n, ((B_box : ℤ) * (B_box : ℤ)) :=
                        Finset.sum_le_sum fun k _ ↦ by
                          have hk := hzbox k
                          have h1 : |z k| * |z k| ≤ (B_box : ℤ) * (B_box : ℤ) :=
                            mul_self_le_mul_self (abs_nonneg _) hk
                          rwa [← sq, sq_abs, sq] at h1
                    _ = ((n * B_box * B_box : ℕ) : ℤ) := by simp [mul_assoc]
                exact_mod_cast hsumZ
              have hz_eq : intToEuclidean z =
                  intToEuclidean (fun k : Fin n ↦ x₀'.getD k.val 0) +
                    ∑ i : Fin d, c i • realRowsOfList d n B₁ i := by
                have h := congrArg intToEuclidean hc
                simp only [map_sub, map_sum, map_zsmul] at h
                change intToEuclidean z = intToEuclidean (fun k : Fin n ↦ x₀'.getD k.val 0) +
                  ∑ i : Fin d, c i • intToEuclidean (intRowsOfList d n B₁ i)
                rw [h]; abel
              have hin_z := abs_real_inner_le_norm (gramSchmidt ℝ (realRowsOfList d n B₁) s)
                (intToEuclidean z)
              have hin_sum : inner ℝ (gramSchmidt ℝ (realRowsOfList d n B₁) s)
                  (∑ i : Fin d, c i • realRowsOfList d n B₁ i) =
                  (c s : ℝ) * ‖gramSchmidt ℝ (realRowsOfList d n B₁) s‖ ^ 2 :=
                inner_gramSchmidt_sum_zsmul _ c habove
              have hin_x0 : |inner ℝ (gramSchmidt ℝ (realRowsOfList d n B₁) s)
                  (intToEuclidean fun k : Fin n ↦ x₀'.getD k.val 0)| ≤
                  ‖gramSchmidt ℝ (realRowsOfList d n B₁) s‖ ^ 2 / 2 := by
                have h := hnear.abs_inner_le s
                have hsub : intToEuclidean (fun k : Fin n ↦ x₀.getD k.val 0) -
                    intToEuclidean (fun k : Fin n ↦ x₀.getD k.val 0 - x₀'.getD k.val 0) =
                    intToEuclidean (fun k : Fin n ↦ x₀'.getD k.val 0) := by
                  rw [← map_sub]; congr 1; funext k; simp
                rwa [hsub] at h
              have hcs_lt : ‖intToEuclidean z‖ <
                  ‖gramSchmidt ℝ (realRowsOfList d n B₁) s‖ / 2 := by
                have hsq_lt : ‖intToEuclidean z‖ ^ 2 <
                    (‖gramSchmidt ℝ (realRowsOfList d n B₁) s‖ / 2) ^ 2 := by
                  rw [div_pow]; linarith
                exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
              have hin_z_lt : |inner ℝ (gramSchmidt ℝ (realRowsOfList d n B₁) s)
                  (intToEuclidean z)| <
                  ‖gramSchmidt ℝ (realRowsOfList d n B₁) s‖ ^ 2 / 2 := by
                calc |inner ℝ (gramSchmidt ℝ (realRowsOfList d n B₁) s) (intToEuclidean z)|
                    ≤ ‖gramSchmidt ℝ (realRowsOfList d n B₁) s‖ * ‖intToEuclidean z‖ := hin_z
                  _ < ‖gramSchmidt ℝ (realRowsOfList d n B₁) s‖ *
                      (‖gramSchmidt ℝ (realRowsOfList d n B₁) s‖ / 2) :=
                      mul_lt_mul_of_pos_left hcs_lt hgs_pos
                  _ = ‖gramSchmidt ℝ (realRowsOfList d n B₁) s‖ ^ 2 / 2 := by ring
              have htri : |(c s : ℝ) * ‖gramSchmidt ℝ (realRowsOfList d n B₁) s‖ ^ 2| <
                  ‖gramSchmidt ℝ (realRowsOfList d n B₁) s‖ ^ 2 := by
                have h1 : (c s : ℝ) * ‖gramSchmidt ℝ (realRowsOfList d n B₁) s‖ ^ 2 =
                    inner ℝ (gramSchmidt ℝ (realRowsOfList d n B₁) s) (intToEuclidean z) -
                    inner ℝ (gramSchmidt ℝ (realRowsOfList d n B₁) s)
                      (intToEuclidean fun k : Fin n ↦ x₀'.getD k.val 0) := by
                  rw [hz_eq, inner_add_right, hin_sum]; ring
                rw [h1]
                exact (abs_sub _ _).trans_lt (by linarith)
              rw [abs_mul, abs_of_pos (sq_pos_of_pos hgs_pos)] at htri
              have hcs_abs : |(c s : ℝ)| < 1 := by
                nlinarith [sq_pos_of_pos hgs_pos]
              have hcsZ : |c s| < 1 := by exact_mod_cast hcs_abs
              rw [abs_lt] at hcsZ; omega
        exact fun s hs ↦ hdown (d - kept) le_rfl s (by omega)
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun i : Fin B₂.length ↦ c ⟨i.val, by omega⟩, ?_⟩
      rw [← hc]
      have hsum_eq : ∑ i : Fin d, c i • intRowsOfList d n B₁ i =
          ∑ i : Fin B₂.length, c ⟨i.val, by omega⟩ • intRowsOfList B₂.length n B₂ i := by
        have hsub : ∑ i : Fin d, c i • intRowsOfList d n B₁ i =
            ∑ i ∈ (Finset.univ.image fun j : Fin B₂.length ↦ (⟨j.val, by omega⟩ : Fin d)),
              c i • intRowsOfList d n B₁ i := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          have hj_ge : kept ≤ j.val := by
            by_contra hlt
            push Not at hlt
            exact hj (Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩)
          rw [hc_zero j hj_ge, zero_smul]
        rw [hsub, Finset.sum_image (f := fun i : Fin d ↦ c i • intRowsOfList d n B₁ i)
          (g := fun j : Fin B₂.length ↦ (⟨j.val, by omega⟩ : Fin d))
          (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [h2rows i]
      exact hsum_eq.symm
  -- Now split on the `x₀'` norm check in `normalizeSubLattice`.
  set xBound : ℤ := ((twoPowUnary n * (n * B_box * B_box) : ℕ) : ℤ)
  have hxBound_eq : xBound = ((2 ^ n * (n * B_box * B_box) : ℕ) : ℤ) := by
    simp [xBound, twoPowUnary_eq]
  have hdef : normalizeSubLattice n B_box x₀ B =
      if decide (intDotList n x₀' x₀' ≤ xBound) then some (x₀', B₂) else none := rfl
  rw [hdef]
  by_cases hxb : intDotList n x₀' x₀' ≤ xBound
  · simp only [hxb, decide_true, ↓reduceIte]
    have hx0_norm_sq : ‖intToEuclidean fun k : Fin n ↦ x₀'.getD k.val 0‖ ^ 2 ≤
        (2 ^ n * (n * B_box * B_box) : ℝ) := by
      rw [norm_sq_intToEuclidean, ← intDotList_eq_dotProduct]
      rw [hxBound_eq] at hxb
      exact_mod_cast hxb
    refine ⟨hx0len, by omega, h2rlen, h2li, ?_, fun k ↦ ?_, fun i k ↦ ?_⟩
    · ext z; exact and_congr_right fun hz ↦ haff_eq z hz
    · have hk_sq : ((x₀'.getD k.val 0 : ℝ)) ^ 2 ≤
          ‖intToEuclidean fun j : Fin n ↦ x₀'.getD j.val 0‖ ^ 2 := by
        rw [norm_sq_intToEuclidean, dotProduct]
        have hle := Finset.single_le_sum (f := fun j : Fin n ↦ x₀'.getD j.val 0 * x₀'.getD j.val 0)
          (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ k)
        rw [sq]; exact_mod_cast hle
      have hsq_le : ((x₀'.getD k.val 0 : ℝ)) ^ 2 ≤ ((2 ^ n * (n * B_box + 1) : ℕ) : ℝ) ^ 2 := by
        have h1 : (2 ^ n * (n * B_box * B_box) : ℝ) ≤ ((2 ^ n * (n * B_box + 1) : ℕ) : ℝ) ^ 2 := by
          have hnat : 2 ^ n * (n * B_box * B_box) ≤ (2 ^ n * (n * B_box + 1)) ^ 2 := by
            have h2p : 2 ^ n ≤ (2 ^ n) ^ 2 := Nat.le_self_pow two_ne_zero _
            have hnb : n * B_box * B_box ≤ (n * B_box + 1) ^ 2 := by
              rcases eq_or_ne n 0 with rfl | hn
              · simp
              · have : n * B_box * B_box ≤ (n * B_box) * (n * B_box) :=
                  Nat.mul_le_mul_left (n * B_box)
                    (Nat.le_mul_of_pos_left B_box (Nat.pos_of_ne_zero hn))
                nlinarith
            rw [mul_pow]; exact Nat.mul_le_mul h2p hnb
          exact_mod_cast hnat
        linarith
      have habs : |(x₀'.getD k.val 0 : ℝ)| ≤ ((2 ^ n * (n * B_box + 1) : ℕ) : ℝ) :=
        abs_le.mpr (abs_le_of_sq_le_sq' (by linarith) (by positivity))
      exact_mod_cast habs
    · -- Bound `|B₂[i][k]|` via `LLL` chain from `kept - 1` + size-reduction!
      have hkept_pos : 0 < kept := by have := i.isLt; omega
      have hlast := hkept_last hkept_pos
      have hd_le_n : d ≤ n := by
        have hcard := h1li.fintype_card_le_finrank
        simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard; exact hcard
      have hgs_le : ∀ j : Fin d, j.val < kept →
          ‖gramSchmidt ℝ (realRowsOfList d n B₁) j‖ ^ 2 ≤
            (2 : ℝ) ^ n * (4 * n * B_box * B_box : ℝ) := fun j hj ↦ by
        have hch := h1red.norm_sq_gramSchmidt_chain (by norm_num : (1 : ℝ) / 4 < 3 / 4)
          j (kept - 1 - j.val) (by omega)
        have h4 : (4 : ℝ) / (4 * (3 / 4) - 1) = 2 := by norm_num
        rw [h4] at hch
        have hfin : (⟨j.val + (kept - 1 - j.val), by omega⟩ : Fin d) = ⟨kept - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin] at hch
        have hpow : (2 : ℝ) ^ (kept - 1 - j.val) ≤ (2 : ℝ) ^ n :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        calc ‖gramSchmidt ℝ (realRowsOfList d n B₁) j‖ ^ 2
            ≤ (2 : ℝ) ^ (kept - 1 - j.val) *
                ‖gramSchmidt ℝ (realRowsOfList d n B₁) ⟨kept - 1, by omega⟩‖ ^ 2 := hch
          _ ≤ (2 : ℝ) ^ n * (4 * n * B_box * B_box : ℝ) :=
              mul_le_mul hpow hlast (sq_nonneg _) (by positivity)
      set iD : Fin d := ⟨i.val, by omega⟩
      have hi_norm_sq : ‖realRowsOfList d n B₁ iD‖ ^ 2 ≤
          ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n * (4 * n * B_box * B_box : ℝ)) := by
        rw [norm_sq_eq_sum_gramSchmidtCoeff]
        have hsum_le : ∑ j ∈ Finset.Iio iD,
            gramSchmidtCoeff ℝ (realRowsOfList d n B₁) iD j ^ 2 *
              ‖gramSchmidt ℝ (realRowsOfList d n B₁) j‖ ^ 2 ≤
            ∑ _j ∈ Finset.Iio iD, ((2 : ℝ) ^ n * (4 * n * B_box * B_box : ℝ)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hμ2 : gramSchmidtCoeff ℝ (realRowsOfList d n B₁) iD j ^ 2 ≤ 1 := by
            have := h1red.sizeReduced iD j (Finset.mem_Iio.mp hj)
            nlinarith [sq_abs (gramSchmidtCoeff ℝ (realRowsOfList d n B₁) iD j),
              abs_nonneg (gramSchmidtCoeff ℝ (realRowsOfList d n B₁) iD j)]
          have hgj := hgs_le j (by
            have := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
            have := i.isLt
            dsimp only [iD] at *; omega)
          calc gramSchmidtCoeff ℝ (realRowsOfList d n B₁) iD j ^ 2 *
                ‖gramSchmidt ℝ (realRowsOfList d n B₁) j‖ ^ 2
              ≤ 1 * ‖gramSchmidt ℝ (realRowsOfList d n B₁) j‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hμ2 (sq_nonneg _)
            _ = ‖gramSchmidt ℝ (realRowsOfList d n B₁) j‖ ^ 2 := one_mul _
            _ ≤ (2 : ℝ) ^ n * (4 * n * B_box * B_box : ℝ) := hgj
        have hcard : (Finset.Iio iD).card ≤ n := by
          have := (Finset.card_le_univ (Finset.Iio iD)).trans_eq (Fintype.card_fin d); omega
        have hsum2 : ∑ _j ∈ Finset.Iio iD, ((2 : ℝ) ^ n * (4 * n * B_box * B_box : ℝ)) ≤
            (n : ℝ) * ((2 : ℝ) ^ n * (4 * n * B_box * B_box : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        have hgi := hgs_le iD (by have := i.isLt; dsimp only [iD]; omega)
        push_cast; linarith
      have hk_sq : ((intRowsOfList B₂.length n B₂ i k : ℝ)) ^ 2 ≤
          ‖realRowsOfList d n B₁ iD‖ ^ 2 := by
        rw [h2rows i, realRowsOfList_apply, norm_sq_intToEuclidean, dotProduct]
        have hle := Finset.single_le_sum
          (f := fun c : Fin n ↦ intRowsOfList d n B₁ iD c * intRowsOfList d n B₁ iD c)
          (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ k)
        rw [sq]; exact_mod_cast hle
      have hbd_sq : ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n * (4 * n * B_box * B_box : ℝ)) ≤
          ((2 ^ (n + 2) * (n + 1) * (B_box + 1) : ℕ) : ℝ) ^ 2 := by
        have hnat : (n + 1) * (2 ^ n * (4 * n * B_box * B_box)) ≤
            (2 ^ (n + 2) * (n + 1) * (B_box + 1)) ^ 2 := by
          have h1 : 4 * 2 ^ n ≤ (2 ^ (n + 2)) ^ 2 := by
            have : 4 * 2 ^ n = 2 ^ (n + 2) := by rw [pow_add]; ring
            rw [this]; exact Nat.le_self_pow two_ne_zero _
          have h2 : (n + 1) * n ≤ (n + 1) ^ 2 := by nlinarith
          have h3 : B_box * B_box ≤ (B_box + 1) ^ 2 := by nlinarith
          have hrew : (n + 1) * (2 ^ n * (4 * n * B_box * B_box)) =
              (4 * 2 ^ n) * ((n + 1) * n) * (B_box * B_box) := by ring
          rw [hrew, mul_pow, mul_pow]
          exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        exact_mod_cast hnat
      have habs : |(intRowsOfList B₂.length n B₂ i k : ℝ)| ≤
          ((2 ^ (n + 2) * (n + 1) * (B_box + 1) : ℕ) : ℝ) :=
        abs_le.mpr (abs_le_of_sq_le_sq' (by linarith) (by positivity))
      exact_mod_cast habs
  · -- `‖x₀'‖² > 2^n n B_box²`: by Babai's theorem, no box point exists in `x₀ + span_ℤ(B)`!
    simp only [hxb, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hzbox, hzmem⟩
    rw [← h1span] at hzmem
    have hdiff_lat : intToEuclidean (fun k : Fin n ↦ x₀.getD k.val 0) - intToEuclidean z ∈
        Submodule.span ℤ (Set.range (realRowsOfList d n B₁)) := by
      have hneg : (fun k : Fin n ↦ x₀.getD k.val 0) - z ∈
          Submodule.span ℤ (Set.range (intRowsOfList d n B₁)) := by
        simpa [neg_sub] using neg_mem hzmem
      rw [realRowsOfList_eq_comp, Set.range_comp, Submodule.span_image, ← map_sub]
      exact Submodule.mem_map_of_mem hneg
    have hbab := hnear.norm_sq_le_two_pow_mul h1red hdiff_lat
    have hlhs : intToEuclidean (fun k : Fin n ↦ x₀.getD k.val 0) -
        intToEuclidean (fun k : Fin n ↦ x₀.getD k.val 0 - x₀'.getD k.val 0) =
        intToEuclidean (fun k : Fin n ↦ x₀'.getD k.val 0) := by
      rw [← map_sub]; congr 1; funext k; simp
    have hrhs : intToEuclidean (fun k : Fin n ↦ x₀.getD k.val 0) -
        (intToEuclidean (fun k : Fin n ↦ x₀.getD k.val 0) - intToEuclidean z) =
        intToEuclidean z := sub_sub_cancel _ _
    rw [hlhs, hrhs] at hbab
    have hd_le_n : d ≤ n := by
      have hcard := h1li.fintype_card_le_finrank
      simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard; exact hcard
    have hz_norm : ‖intToEuclidean z‖ ^ 2 ≤ (n * B_box * B_box : ℝ) := by
      rw [norm_sq_intToEuclidean, dotProduct]
      have hsumZ : ∑ k : Fin n, z k * z k ≤ ((n * B_box * B_box : ℕ) : ℤ) := by
        calc ∑ k : Fin n, z k * z k
            ≤ ∑ _k : Fin n, ((B_box : ℤ) * (B_box : ℤ)) :=
              Finset.sum_le_sum fun k _ ↦ by
                have hk := hzbox k
                have h1 : |z k| * |z k| ≤ (B_box : ℤ) * (B_box : ℤ) :=
                  mul_self_le_mul_self (abs_nonneg _) hk
                rwa [← sq, sq_abs, sq] at h1
          _ = ((n * B_box * B_box : ℕ) : ℤ) := by simp [mul_assoc]
      exact_mod_cast hsumZ
    have hpow : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hd_le_n
    have hx0_leR : ‖intToEuclidean fun k : Fin n ↦ x₀'.getD k.val 0‖ ^ 2 ≤
        ((2 ^ n * (n * B_box * B_box) : ℕ) : ℝ) := by
      calc ‖intToEuclidean fun k : Fin n ↦ x₀'.getD k.val 0‖ ^ 2
          ≤ 2 ^ d * ‖intToEuclidean z‖ ^ 2 := hbab
        _ ≤ 2 ^ n * (n * B_box * B_box : ℝ) :=
            mul_le_mul hpow hz_norm (sq_nonneg _) (by positivity)
        _ = ((2 ^ n * (n * B_box * B_box) : ℕ) : ℝ) := by push_cast; ring
    have hx0_leZ : intDotList n x₀' x₀' ≤ xBound := by
      rw [hxBound_eq, intDotList_eq_dotProduct]
      rw [norm_sq_intToEuclidean] at hx0_leR
      exact_mod_cast hx0_leR
    exact hxb hx0_leZ

end CorrectnessProofs

end Papers.arxiv_2409_03681
