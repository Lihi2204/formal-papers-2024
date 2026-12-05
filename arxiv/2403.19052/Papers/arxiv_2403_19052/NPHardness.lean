module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Bonerath, Martin Nöllenburg, Soeren
   Terziadis, Markus Wallinger, Jules Wulms, "Boundary Labeling in a Circular Orbit",
   arXiv:2403.19052, https://arxiv.org/abs/2403.19052. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19052.NPHardnessDefs
import Papers.arxiv_2403_19052.NPHardnessYes
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2.2: NP-Hardness of Non-Uniform Orbital Labeling (Theorem 4.9)

Formalization of Theorem 4.9 of *Boundary Labeling in a Circular Orbit* (`arXiv:2403.19052`,
`paper.md:194–212`): deciding whether a crossing-free orbital boundary labeling of total leader
length at most `k` exists is `Cslib.Complexity.NPHard` for all three COSA variants
`C^free O^free S_≢ A_≡^free`, `C^free O^free S_≢ A_≡^locked`, and `C^free O^free S_≢ A_≢^locked`.

We also include `theorem_4_9_odd_sum_counterexample`, showing that the literal parameter choice in
`paper.md:202–210` (`C = S + 1`, `r ∈ ((S + 1)/(4π), (S + 1)/(2π))`, `k = L_radial + 1/2`)
admits a crossing-free labeling below budget for the NO-instance `X = [1, 2]` (odd sum `S = 3`),
because `|A - B| = 1` instead of `≥ 2`.

## Main results

* `Papers.arxiv_2403_19052.theorem_4_9_uniformFree`:
  `NPHard encOrbitalDecisionInstance OrbitalDecisionUniformFree`.
* `Papers.arxiv_2403_19052.theorem_4_9_uniformLocked`:
  `NPHard encOrbitalDecisionInstance (OrbitalDecisionUniformLocked ρ hρ0 hρ1)` for every
  `ρ ∈ [0, 1]`.
* `Papers.arxiv_2403_19052.theorem_4_9_nonUniformLocked`:
  `NPHard encOrbitalDecisionLockedInstance OrbitalDecisionNonUniformLocked`.
* `Papers.arxiv_2403_19052.theorem_4_9_odd_sum_counterexample`: compiling witness for the
  factor-of-2 odd-sum oversight in `paper.md:202–210`.
-/

public section

namespace Papers.arxiv_2403_19052

open Cslib.Complexity

/-! ### Converse (NO-Direction) Proof for the `Partition` Reduction -/

/-- Step 1–3 of the converse proof: if any labeling `L` of `partitionToOrbital l` satisfies
`L.totalLength ≤ (partitionToOrbital l).budget`, then the circular arc distance between the ports
of `p_U` and `p_D` is strictly larger than `π - π / (S + 2)`. -/
private lemma partitionToOrbital_no_arc_bound (l : List ℕ)
    (anc : AnchorMode (partitionToOrbital l).features.length)
    (L : RawLabeling ((partitionToOrbital l).toOrbitalInstance
      (partitionToOrbital_wellFormed l) anc))
    (hlen : L.totalLength ≤ ((partitionToOrbital l).budget : ℝ)) :
    Real.pi - arcDist
        (L.portAngle ⟨0, by rw [partitionToOrbital_features_length]; omega⟩)
        (L.portAngle ⟨1, by rw [partitionToOrbital_features_length]; omega⟩) <
      Real.pi / (((nonzeroEntries l).sum + 2 : ℕ) : ℝ) := by
  classical
  have htwoPi : twoPi = 2 * Real.pi := rfl
  let I := partitionToOrbital l
  let hwf := partitionToOrbital_wellFormed l
  let inst := I.toOrbitalInstance hwf anc
  let l' := nonzeroEntries l
  let n := l'.length
  let S := l'.sum
  let N := n + 1
  let M := 8 * N * N
  let R := M * (S + 2)
  let rU := 6 * N * N * (S + 2)
  let rD := rU + 1
  have hlen_I : I.features.length = n + 2 := partitionToOrbital_features_length l
  let iU : Fin I.features.length := ⟨0, by omega⟩
  let iD : Fin I.features.length := ⟨1, by omega⟩
  let iIn : Fin n → Fin I.features.length := fun i => ⟨i.val + 2, by omega⟩
  have hfeats_eq := partitionToOrbital_features l
  have hfU : I.features[iU] = OrbitalFeatureInput.mk 0 (rU : ℤ) 1 := by
    simp only [I, iU, Fin.getElem_fin, hfeats_eq, List.getElem_cons_zero]; rfl
  have hfD : I.features[iD] = OrbitalFeatureInput.mk 0 (-(rD : ℤ)) 1 := by
    simp only [I, iD, Fin.getElem_fin, hfeats_eq, List.getElem_cons_succ,
      List.getElem_cons_zero]; rfl
  have hfIn : ∀ i : Fin n, I.features[iIn i] =
      OrbitalFeatureInput.mk 0 ((i.val + 1 : ℕ) : ℤ) l'[i.val] := by
    intro i; simp [I, iIn, hfeats_eq, l', List.getElem_zipIdx]
  have hrU_eq : (inst.features iU).radius = (rU : ℝ) := by
    rw [I.toOrbitalInstance_features_radius hwf anc iU, hfU]
    simp only [Int.cast_zero, zero_pow two_ne_zero, zero_add, Int.cast_natCast]
    exact Real.sqrt_sq (Nat.cast_nonneg rU)
  have hrD_eq : (inst.features iD).radius = (rD : ℝ) := by
    rw [I.toOrbitalInstance_features_radius hwf anc iD, hfD]
    simp only [Int.cast_zero, zero_pow two_ne_zero, zero_add, Int.cast_neg,
      Int.cast_natCast, neg_sq]
    exact Real.sqrt_sq (Nat.cast_nonneg rD)
  have hrIn_eq : ∀ i : Fin n, (inst.features (iIn i)).radius = ((i.val + 1 : ℕ) : ℝ) := by
    intro i
    rw [I.toOrbitalInstance_features_radius hwf anc (iIn i), hfIn i]
    simp only [Int.cast_zero, zero_pow two_ne_zero, zero_add, Int.cast_natCast]
    exact Real.sqrt_sq (Nat.cast_nonneg (i.val + 1))
  have hφU_eq : (inst.features iU).angle = Real.pi / 2 := by
    rw [I.toOrbitalInstance_features_angle hwf anc iU, hfU]
    simp only [Int.cast_zero, Int.cast_natCast]
    exact arg_of_zero_pos (rU : ℝ) (by positivity)
  have hφD_eq : (inst.features iD).angle = -(Real.pi / 2) := by
    rw [I.toOrbitalInstance_features_angle hwf anc iD, hfD]
    simp only [Int.cast_zero, Int.cast_neg, Int.cast_natCast]
    have hpos : (0 : ℝ) < (rD : ℝ) := by positivity
    exact arg_of_zero_neg _ (by linarith)
  have hS2_pos : (0 : ℝ) < ((S + 2 : ℕ) : ℝ) := by positivity
  have hiIn_inj : Function.Injective iIn := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp only [iIn] at this; omega)
  have hrad_part : ∑ j : Fin I.features.length, (inst.disk.radius - (inst.features j).radius) =
      (((n + 2) * R - (rU + rD + (l'.zipIdx.map fun p => p.2 + 1).sum) : ℕ) : ℝ) := by
    have hsum_rad : ∑ j : Fin I.features.length, (inst.features j).radius =
        ((rU + rD + (l'.zipIdx.map fun p => p.2 + 1).sum : ℕ) : ℝ) := by
      rw [sum_zipIdx_succ l']
      have huniv : (Finset.univ : Finset (Fin I.features.length)) =
          insert iU (insert iD (Finset.univ.image iIn)) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        by_cases h0 : j.val = 0
        · left; exact Fin.ext h0
        · by_cases h1 : j.val = 1
          · right; left; exact Fin.ext h1
          · right; right; exact ⟨⟨j.val - 2, by omega⟩, Fin.ext (by dsimp only [iIn]; omega)⟩
      rw [huniv, Finset.sum_insert (by
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
              not_exists]
            exact ⟨fun h => by have := congrArg Fin.val h; dsimp only [iU, iD] at this; omega,
              fun i h => by have := congrArg Fin.val h; dsimp only [iU, iIn] at this; omega⟩),
          Finset.sum_insert (by
            simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
            exact fun i h => by have := congrArg Fin.val h; dsimp only [iD, iIn] at this; omega),
          Finset.sum_image (fun a _ b _ h => hiIn_inj h), hrU_eq, hrD_eq]
      have hin : ∑ i : Fin n, (inst.features (iIn i)).radius =
          ((∑ i : Fin n, (i.val + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => hrIn_eq i
      rw [hin]
      have hcast : ((rU + rD + ∑ i : Fin n, (i.val + 1) : ℕ) : ℝ) =
          (rU : ℝ) + (rD : ℝ) + ((∑ i : Fin n, (i.val + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_add]
      linarith
    have hle_sum : rU + rD + (l'.zipIdx.map fun p => p.2 + 1).sum ≤ (n + 2) * R := by
      rw [sum_zipIdx_succ l']
      have h1 : ∑ i : Fin l'.length, (i.val + 1) ≤ n * n := sum_inner_le_sq l'.length
      have hN : 1 ≤ N := by omega
      have hNN : 1 ≤ N * N := Nat.mul_pos hN hN
      have hP : 2 ≤ N * N * (S + 2) := by
        calc 2 = 1 * 2 := by ring
          _ ≤ (N * N) * (S + 2) := Nat.mul_le_mul hNN (by omega)
      have h2 : rU + rD ≤ 2 * R := by
        have hr1 : rU + rD = 12 * (N * N * (S + 2)) + 1 := by dsimp only [rD, rU]; ring
        have hr2 : 2 * R = 16 * (N * N * (S + 2)) := by dsimp only [R, M]; ring
        omega
      have h3 : n * n ≤ n * R := Nat.mul_le_mul_left n (by
        have ha : n ≤ N := by omega
        have hb : N ≤ N * N := Nat.le_mul_of_pos_right N hN
        have hc : N * N ≤ N * N * (S + 2) := Nat.le_mul_of_pos_right _ (by omega)
        have hd : R = 8 * (N * N * (S + 2)) := by dsimp only [R, M]; ring
        omega)
      have h4 : (n + 2) * R = n * R + 2 * R := by ring
      omega
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsum_rad, I.toOrbitalInstance_disk_radius hwf anc,
      show I.radius = R from partitionToOrbital_radius l, hlen_I, Nat.cast_sub hle_sum,
      ← Nat.cast_mul]
  have hsplit : L.totalLength =
      (∑ j : Fin I.features.length, (inst.disk.radius - (inst.features j).radius)) +
      (∑ j : Fin I.features.length, (inst.features j).radius * (L.leader j).orbitalAngle) := by
    rw [RawLabeling.totalLength_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [Leader.length_eq, leaderLengthFn_eq]
  have horb_sum_le : ∑ j : Fin I.features.length,
      (inst.features j).radius * (L.leader j).orbitalAngle ≤ (2 * M : ℝ) := by
    have hbud : (I.budget : ℝ) =
        (((n + 2) * R - (rU + rD + (l'.zipIdx.map fun p => p.2 + 1).sum) : ℕ) : ℝ) +
          (2 * M : ℝ) := by
      rw [show I.budget = (n + 2) * R - (rU + rD + (l'.zipIdx.map fun p => p.2 + 1).sum) + 2 * M
        from partitionToOrbital_budget l]
      push_cast; rfl
    linarith
  have hUD_le : (rU : ℝ) * (L.leader iU).orbitalAngle + (rD : ℝ) * (L.leader iD).orbitalAngle ≤
      (2 * M : ℝ) := by
    have hiUD : iU ≠ iD := fun h => by
      have := congrArg Fin.val h; dsimp only [iU, iD] at this; omega
    have h2 : (inst.features iU).radius * (L.leader iU).orbitalAngle +
        (inst.features iD).radius * (L.leader iD).orbitalAngle ≤
        ∑ j : Fin I.features.length, (inst.features j).radius * (L.leader j).orbitalAngle := by
      have hsub : ({iU, iD} : Finset (Fin I.features.length)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun j => (inst.features j).radius * (L.leader j).orbitalAngle) hsub fun j _ _ =>
        mul_nonneg (inst.features j).radius_pos.le (Leader.orbitalAngle_nonneg (L.leader j))
      rwa [Finset.sum_pair hiUD] at hsum2
    rw [hrU_eq, hrD_eq] at h2
    exact h2.trans horb_sum_le
  have hθ_sum_lt : (L.leader iU).orbitalAngle + (L.leader iD).orbitalAngle <
      Real.pi / ((S + 2 : ℕ) : ℝ) := by
    have hrU_le_rD : (rU : ℝ) ≤ (rD : ℝ) := by exact_mod_cast (show rU ≤ rD by omega)
    have hN2_pos : (0 : ℝ) < ((N * N : ℕ) : ℝ) := by positivity
    have hbound1 : (rU : ℝ) * ((L.leader iU).orbitalAngle + (L.leader iD).orbitalAngle) ≤
        (2 * M : ℝ) := by
      nlinarith [Leader.orbitalAngle_nonneg (L.leader iD)]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [lt_div_iff₀ hS2_pos]
    have hfactor : (rU : ℝ) = 6 * ((N * N : ℕ) : ℝ) * ((S + 2 : ℕ) : ℝ) := by
      change ((6 * N * N * (S + 2) : ℕ) : ℝ) = _; push_cast; ring
    have hMfactor : (2 * M : ℝ) = 16 * ((N * N : ℕ) : ℝ) := by
      change 2 * ((8 * N * N : ℕ) : ℝ) = _; push_cast; ring
    rw [hfactor, hMfactor] at hbound1
    nlinarith
  have harc_U : arcDist (Real.pi / 2) (L.portAngle iU) ≤ (L.leader iU).orbitalAngle := by
    rw [Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, RawLabeling.leader_dir, hφU_eq]
    exact arcDist_le_directedAngle _ _ _
  have harc_D : arcDist (L.portAngle iD) (-(Real.pi / 2)) ≤ (L.leader iD).orbitalAngle := by
    rw [arcDist_comm, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
      RawLabeling.leader_dir, hφD_eq]
    exact arcDist_le_directedAngle _ _ _
  have harc_opp : arcDist (Real.pi / 2) (-(Real.pi / 2)) = Real.pi := by
    rw [arcDist_eq_min, ccwDist_eq_wrapAngle, cwDist_eq_wrapAngle,
      show -(Real.pi / 2) - Real.pi / 2 = Real.pi - twoPi by rw [htwoPi]; ring,
      show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring, wrapAngle_sub_twoPi,
      wrapAngle_eq_self Real.pi_pos.le (by rw [htwoPi]; linarith [Real.pi_pos]), min_self]
  have h1 := arcDist_triangle (Real.pi / 2) (L.portAngle iU) (-(Real.pi / 2))
  have h2 := arcDist_triangle (L.portAngle iU) (L.portAngle iD) (-(Real.pi / 2))
  rw [harc_opp] at h1
  linarith

/-- Key converse helper: for `I := partitionToOrbital l`, if ANY valid crossing-free labeling
with `L.ratios iU = L.ratios iD` has `L.totalLength ≤ I.budget`, then `l ∈ Partition`. -/
private lemma partitionToOrbital_no (l : List ℕ)
    (anc : AnchorMode (partitionToOrbital l).features.length)
    (L : RawLabeling ((partitionToOrbital l).toOrbitalInstance
      (partitionToOrbital_wellFormed l) anc))
    (hL_ratio : L.ratios ⟨0, by rw [partitionToOrbital_features_length]; omega⟩ =
      L.ratios ⟨1, by rw [partitionToOrbital_features_length]; omega⟩)
    (hlen : L.totalLength ≤ ((partitionToOrbital l).budget : ℝ)) :
    l ∈ Partition := by
  classical
  have htwoPi : twoPi = 2 * Real.pi := rfl
  let I := partitionToOrbital l
  let hwf := partitionToOrbital_wellFormed l
  let inst := I.toOrbitalInstance hwf anc
  let l' := nonzeroEntries l
  let n := l'.length
  let S := l'.sum
  let N := n + 1
  let M := 8 * N * N
  let R := M * (S + 2)
  let rU := 6 * N * N * (S + 2)
  let rD := rU + 1
  have hlen_I : I.features.length = n + 2 := partitionToOrbital_features_length l
  have hW_eq : (I.features.map (·.labelWeight)).sum = S + 2 := orbital_totalWeight_eq l
  let iU : Fin I.features.length := ⟨0, by omega⟩
  let iD : Fin I.features.length := ⟨1, by omega⟩
  let iIn : Fin n → Fin I.features.length := fun i => ⟨i.val + 2, by omega⟩
  have hfeats_eq := partitionToOrbital_features l
  have hfU : I.features[iU] = OrbitalFeatureInput.mk 0 (rU : ℤ) 1 := by
    simp only [I, iU, Fin.getElem_fin, hfeats_eq, List.getElem_cons_zero]; rfl
  have hfD : I.features[iD] = OrbitalFeatureInput.mk 0 (-(rD : ℤ)) 1 := by
    simp only [I, iD, Fin.getElem_fin, hfeats_eq, List.getElem_cons_succ,
      List.getElem_cons_zero]; rfl
  have hfIn : ∀ i : Fin n, I.features[iIn i] =
      OrbitalFeatureInput.mk 0 ((i.val + 1 : ℕ) : ℤ) l'[i.val] := by
    intro i; simp [I, iIn, hfeats_eq, l', List.getElem_zipIdx]
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hS2_pos : (0 : ℝ) < ((S + 2 : ℕ) : ℝ) := by positivity
  have hspan_eq : ∀ j : Fin I.features.length,
      inst.labelAngleSpan j = twoPi * (I.features[j].labelWeight : ℝ) / ((S + 2 : ℕ) : ℝ) := by
    intro j
    rw [OrbitalInstance.labelAngleSpan_eq, I.toOrbitalInstance_features_labelLen hwf anc j,
      I.toOrbitalInstance_disk_circumference hwf anc, hW_eq]
    have hIR : (0 : ℝ) < (I.radius : ℝ) := by
      rw [show I.radius = R from partitionToOrbital_radius l]; exact hR_pos
    field_simp [twoPi_pos.ne', hIR.ne', hS2_pos.ne']
  have hspanU : inst.labelAngleSpan iU = twoPi / ((S + 2 : ℕ) : ℝ) := by
    rw [hspan_eq iU, hfU]; simp
  have hspanD : inst.labelAngleSpan iD = twoPi / ((S + 2 : ℕ) : ℝ) := by
    rw [hspan_eq iD, hfD]; simp
  have hiIn_inj : Function.Injective iIn := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp only [iIn] at this; omega)
  have hpi_sub_lt : Real.pi - arcDist (L.portAngle iU) (L.portAngle iD) <
      Real.pi / ((S + 2 : ℕ) : ℝ) :=
    partitionToOrbital_no_arc_bound l anc L hlen
  -- Step 4: Compute `arcDist (L.portAngle iU) (L.portAngle iD)` via weight `W_between`.
  let sU := L.order.symm iU
  let sD := L.order.symm iD
  have hs_ne : sU ≠ sD := fun h => by
    have := L.order.symm.injective h
    have := congrArg Fin.val this; dsimp only [iU, iD] at this; omega
  let betweenSlots : Finset (Fin I.features.length) :=
    if sU.val < sD.val then
      Finset.univ.filter fun s => sU.val < s.val ∧ s.val < sD.val
    else
      Finset.univ.filter fun s => sD.val < s.val ∧ s.val < sU.val
  let W_between : ℕ := ∑ s ∈ betweenSlots, I.features[L.order s].labelWeight
  have hbetween_no_UD : sU ∉ betweenSlots ∧ sD ∉ betweenSlots := by
    dsimp only [betweenSlots]; split_ifs <;> simp
  have hbetween_sub : betweenSlots.image L.order ⊆ Finset.univ.image iIn := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    have hneU : L.order s ≠ iU := fun h => hbetween_no_UD.1 (by
      have : s = sU := L.order.injective (by simp [sU, h]); rwa [← this])
    have hneD : L.order s ≠ iD := fun h => hbetween_no_UD.2 (by
      have : s = sD := L.order.injective (by simp [sD, h]); rwa [← this])
    have hv0 : (L.order s).val ≠ 0 := fun h => hneU (Fin.ext h)
    have hv1 : (L.order s).val ≠ 1 := fun h => hneD (Fin.ext h)
    have hlt_len : (L.order s).val < n + 2 := hlen_I ▸ (L.order s).isLt
    exact Finset.mem_image.mpr ⟨⟨(L.order s).val - 2, by omega⟩, Finset.mem_univ _,
      Fin.ext (by dsimp only [iIn]; omega)⟩
  let A : Finset (Fin n) := Finset.univ.filter fun i => iIn i ∈ betweenSlots.image L.order
  have hA_sum_eq : ∑ i ∈ A, l'[i.val] = W_between := by
    have h1 : W_between = ∑ x ∈ betweenSlots.image L.order, I.features[x].labelWeight := by
      dsimp only [W_between]
      rw [Finset.sum_image (fun a _ b _ h => L.order.injective h)]
    rw [h1]
    refine Finset.sum_bij (fun i _ => iIn i) (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => hiIn_inj h) ?_ (fun i _ => by rw [hfIn i])
    intro x hx
    rcases Finset.mem_image.mp (hbetween_sub hx) with ⟨i, _, rfl⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hW_le_S : W_between ≤ S := by
    rw [← hA_sum_eq]
    calc
      ∑ i ∈ A, l'[i.val] ≤ ∑ i : Fin n, l'[i.val] :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = S := Fin.sum_univ_getElem l'
  -- Express `|L.portAngle iD - L.portAngle iU| = twoPi * (1 + W_between) / (S + 2)`:
  have hport_diff_abs : |L.portAngle iD - L.portAngle iU| =
      twoPi * ((1 + W_between : ℕ) : ℝ) / ((S + 2 : ℕ) : ℝ) := by
    have hrat_eq : L.ratios iU = L.ratios iD := hL_ratio
    rw [RawLabeling.portAngle_eq, RawLabeling.portAngle_eq,
      RawLabeling.labelStartAngle_eq, RawLabeling.labelStartAngle_eq,
      hrat_eq, hspanU, hspanD]
    have hcancel : (L.baseAngle + inst.prefixAngle L.order sD +
        L.ratios iD * (twoPi / ((S + 2 : ℕ) : ℝ))) -
        (L.baseAngle + inst.prefixAngle L.order sU +
        L.ratios iD * (twoPi / ((S + 2 : ℕ) : ℝ))) =
        inst.prefixAngle L.order sD - inst.prefixAngle L.order sU := by ring
    change |(L.baseAngle + inst.prefixAngle L.order sD +
        L.ratios iD * (twoPi / ((S + 2 : ℕ) : ℝ))) -
        (L.baseAngle + inst.prefixAngle L.order sU +
        L.ratios iD * (twoPi / ((S + 2 : ℕ) : ℝ)))| = _
    rw [hcancel, OrbitalInstance.prefixAngle_eq, OrbitalInstance.prefixAngle_eq]
    have hs_lt_or_gt : sU.val < sD.val ∨ sD.val < sU.val :=
      lt_or_gt_of_ne fun h => hs_ne (Fin.ext h)
    rcases hs_lt_or_gt with hlt | hgt
    · have hfilt_eq : (Finset.univ.filter fun s : Fin I.features.length => s.val < sD.val) =
          insert sU (betweenSlots ∪
            (Finset.univ.filter fun s : Fin I.features.length => s.val < sU.val)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_union, betweenSlots, hlt, ↓reduceIte, Fin.ext_iff]
        omega
      have hdisj : Disjoint betweenSlots
          (Finset.univ.filter fun s : Fin I.features.length => s.val < sU.val) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        simp only [betweenSlots, hlt, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
          true_and] at hs1 hs2
        omega
      have hnotmem : sU ∉ betweenSlots ∪
          (Finset.univ.filter fun s : Fin I.features.length => s.val < sU.val) := by
        simp only [Finset.mem_union, betweenSlots, hlt, ↓reduceIte, Finset.mem_filter,
          Finset.mem_univ, true_and, not_or]
        omega
      rw [hfilt_eq, Finset.sum_insert hnotmem, Finset.sum_union hdisj,
        Equiv.apply_symm_apply, hspanU]
      have hsum_bet : ∑ s ∈ betweenSlots, inst.labelAngleSpan (L.order s) =
          twoPi * (W_between : ℝ) / ((S + 2 : ℕ) : ℝ) := by
        trans (∑ s ∈ betweenSlots, twoPi * (I.features[L.order s].labelWeight : ℝ) /
            ((S + 2 : ℕ) : ℝ))
        · exact Finset.sum_congr rfl fun s _ => hspan_eq (L.order s)
        · rw [← Finset.sum_div, ← Finset.mul_sum]; dsimp only [W_between]; rw [Nat.cast_sum]
      rw [hsum_bet]
      have hval : twoPi / ((S + 2 : ℕ) : ℝ) + (twoPi * (W_between : ℝ) / ((S + 2 : ℕ) : ℝ) +
          (∑ j ∈ Finset.univ.filter fun j : Fin I.features.length => j.val < sU.val,
            inst.labelAngleSpan (L.order j))) -
          (∑ j ∈ Finset.univ.filter fun j : Fin I.features.length => j.val < sU.val,
            inst.labelAngleSpan (L.order j)) =
          twoPi * ((1 + W_between : ℕ) : ℝ) / ((S + 2 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hval, abs_of_pos (div_pos (mul_pos twoPi_pos (by positivity)) hS2_pos)]
    · have hnotlt : ¬ sU.val < sD.val := by omega
      have hfilt_eq : (Finset.univ.filter fun s : Fin I.features.length => s.val < sU.val) =
          insert sD (betweenSlots ∪
            (Finset.univ.filter fun s : Fin I.features.length => s.val < sD.val)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_union, betweenSlots, hnotlt, ↓reduceIte, Fin.ext_iff]
        omega
      have hdisj : Disjoint betweenSlots
          (Finset.univ.filter fun s : Fin I.features.length => s.val < sD.val) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        simp only [betweenSlots, hnotlt, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
          true_and] at hs1 hs2
        omega
      have hnotmem : sD ∉ betweenSlots ∪
          (Finset.univ.filter fun s : Fin I.features.length => s.val < sD.val) := by
        simp only [Finset.mem_union, betweenSlots, hnotlt, ↓reduceIte, Finset.mem_filter,
          Finset.mem_univ, true_and, not_or]
        omega
      rw [hfilt_eq, Finset.sum_insert hnotmem, Finset.sum_union hdisj,
        Equiv.apply_symm_apply, hspanD]
      have hsum_bet : ∑ s ∈ betweenSlots, inst.labelAngleSpan (L.order s) =
          twoPi * (W_between : ℝ) / ((S + 2 : ℕ) : ℝ) := by
        trans (∑ s ∈ betweenSlots, twoPi * (I.features[L.order s].labelWeight : ℝ) /
            ((S + 2 : ℕ) : ℝ))
        · exact Finset.sum_congr rfl fun s _ => hspan_eq (L.order s)
        · rw [← Finset.sum_div, ← Finset.mul_sum]; dsimp only [W_between]; rw [Nat.cast_sum]
      rw [hsum_bet]
      have hval : (∑ j ∈ Finset.univ.filter fun j : Fin I.features.length => j.val < sD.val,
            inst.labelAngleSpan (L.order j)) -
          (twoPi / ((S + 2 : ℕ) : ℝ) + (twoPi * (W_between : ℝ) / ((S + 2 : ℕ) : ℝ) +
          (∑ j ∈ Finset.univ.filter fun j : Fin I.features.length => j.val < sD.val,
            inst.labelAngleSpan (L.order j)))) =
          -(twoPi * ((1 + W_between : ℕ) : ℝ) / ((S + 2 : ℕ) : ℝ)) := by
        push_cast; ring
      rw [hval, abs_neg, abs_of_pos (div_pos (mul_pos twoPi_pos (by positivity)) hS2_pos)]
  set Δ := twoPi * ((1 + W_between : ℕ) : ℝ) / ((S + 2 : ℕ) : ℝ)
  have hΔ_pos : 0 < Δ := div_pos (mul_pos twoPi_pos (by positivity)) hS2_pos
  have hΔ_lt : Δ < twoPi := by
    rw [div_lt_iff₀ hS2_pos]
    have hlt_nat : 1 + W_between < S + 2 := by omega
    have hlt_real : ((1 + W_between : ℕ) : ℝ) < ((S + 2 : ℕ) : ℝ) := by exact_mod_cast hlt_nat
    nlinarith [twoPi_pos]
  have harc_UD : arcDist (L.portAngle iU) (L.portAngle iD) = min Δ (twoPi - Δ) := by
    rcases le_total (L.portAngle iU) (L.portAngle iD) with hle | hle
    · have hsub : L.portAngle iD - L.portAngle iU = Δ := by
        rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hport_diff_abs
      rw [arcDist_eq_min, ccwDist_eq_wrapAngle, cwDist_eq_wrapAngle, hsub,
        show L.portAngle iU - L.portAngle iD = (twoPi - Δ) - twoPi by linarith,
        wrapAngle_sub_twoPi, wrapAngle_eq_self hΔ_pos.le hΔ_lt,
        wrapAngle_eq_self (by linarith) (by linarith)]
    · have hsub : L.portAngle iU - L.portAngle iD = Δ := by
        rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hport_diff_abs
        linarith
      rw [arcDist_eq_min, ccwDist_eq_wrapAngle, cwDist_eq_wrapAngle, hsub,
        show L.portAngle iD - L.portAngle iU = (twoPi - Δ) - twoPi by linarith,
        wrapAngle_sub_twoPi, wrapAngle_eq_self hΔ_pos.le hΔ_lt,
        wrapAngle_eq_self (by linarith) (by linarith), min_comm]
  -- Step 5: Therefore `2 * W_between = S`, proving `l' ∈ Partition` and hence `l ∈ Partition`.
  have h2W_eq_S : 2 * W_between = S := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hge1 : 2 * W_between + 1 ≤ S := by omega
      have hΔ_le : Δ ≤ Real.pi - Real.pi / ((S + 2 : ℕ) : ℝ) := by
        dsimp only [Δ]
        rw [htwoPi]
        have h1 : ((2 * W_between + 1 : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hge1
        have hdiff_eq : Real.pi - Real.pi / ((S + 2 : ℕ) : ℝ) -
            2 * Real.pi * ((1 + W_between : ℕ) : ℝ) / ((S + 2 : ℕ) : ℝ) =
            Real.pi * ((S : ℝ) - (2 * (W_between : ℝ) + 1)) / ((S + 2 : ℕ) : ℝ) := by
          push_cast; field_simp [hS2_pos.ne']; ring
        have hnonneg :
            0 ≤ Real.pi * ((S : ℝ) - (2 * (W_between : ℝ) + 1)) / ((S + 2 : ℕ) : ℝ) := by
          apply div_nonneg (mul_nonneg Real.pi_pos.le _) hS2_pos.le
          push_cast at h1; linarith
        linarith
      have hmin_le : arcDist (L.portAngle iU) (L.portAngle iD) ≤ Δ := by
        rw [harc_UD]; exact min_le_left _ _
      linarith
    · have hge1 : S + 1 ≤ 2 * W_between := by omega
      have h2Δ_le : twoPi - Δ ≤ Real.pi - Real.pi / ((S + 2 : ℕ) : ℝ) := by
        dsimp only [Δ]
        rw [htwoPi]
        have h1 : ((S + 1 : ℕ) : ℝ) ≤ ((2 * W_between : ℕ) : ℝ) := by exact_mod_cast hge1
        have hdiff_eq : Real.pi - Real.pi / ((S + 2 : ℕ) : ℝ) -
            (2 * Real.pi - 2 * Real.pi * ((1 + W_between : ℕ) : ℝ) / ((S + 2 : ℕ) : ℝ)) =
            Real.pi * (2 * (W_between : ℝ) - ((S : ℝ) + 1)) / ((S + 2 : ℕ) : ℝ) := by
          push_cast; field_simp [hS2_pos.ne']; ring
        have hnonneg :
            0 ≤ Real.pi * (2 * (W_between : ℝ) - ((S : ℝ) + 1)) / ((S + 2 : ℕ) : ℝ) := by
          apply div_nonneg (mul_nonneg Real.pi_pos.le _) hS2_pos.le
          push_cast at h1; linarith
        linarith
      have hmin_le : arcDist (L.portAngle iU) (L.portAngle iD) ≤ twoPi - Δ := by
        rw [harc_UD]; exact min_le_right _ _
      linarith
  have hl'_mem : l' ∈ Partition := by
    rw [mem_Partition_iff]
    refine ⟨A.val.map fun i : Fin n => l'[i.val], ?_, ?_⟩
    · have hle_univ : A.val ≤ (Finset.univ : Finset (Fin n)).val :=
        Finset.val_le_iff.mpr (Finset.subset_univ A)
      have hmap_le := Multiset.map_le_map (f := fun i : Fin n => l'[i.val]) hle_univ
      have huniv_eq : ((Finset.univ : Finset (Fin n)).val.map fun i : Fin n => l'[i.val]) =
          (l' : Multiset ℕ) := by
        have hlist : (List.finRange n).map (fun i : Fin n => l'[i.val]) = l' := by
          apply List.ext_getElem (by simp [n])
          intro i hi _; simp
        have h1 : (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) := rfl
        rw [h1, Multiset.map_coe, hlist]
      rwa [huniv_eq] at hmap_le
    · change 2 * ∑ i ∈ A, l'[i.val] = S
      rw [hA_sum_eq, h2W_eq_S]
  exact (nonzeroEntries_mem_Partition_iff l).mp hl'_mem

/-! ### Theorem 4.9: NP-Hardness for All Three COSA Variants -/

/-- **Theorem 4.9 (Variant 1: `C^free O^free S_≢ A_≡^free`, `paper.md:194`)**:
Deciding whether an instance of `C^free O^free S_≢ A_≡^free` admits a crossing-free orbital
labeling of total leader length at most `k` is `Cslib.Complexity.NPHard`. -/
theorem theorem_4_9_uniformFree :
    NPHard encOrbitalDecisionInstance OrbitalDecisionUniformFree := by
  refine Partition_npHard.trans ⟨partitionToOrbital, computableInPolyTime_partitionToOrbital, ?_⟩
  intro l
  rw [mem_orbitalDecisionUniformFree_iff]
  constructor
  · intro hpart
    refine ⟨partitionToOrbital_wellFormed l, ?_⟩
    exact partitionToOrbital_yes l hpart le_rfl zero_le_one .uniformFree trivial
  · rintro ⟨hwf, L, hval, hlen⟩
    have hcosa := (RawLabeling.satisfiesCOSA_iff L).mp ((isValidLabeling_iff _ L).mp hval).1
    have hanc := hcosa.2.2
    rw [OrbitalDecisionInstance.toOrbitalInstance_anchorMode] at hanc
    rcases hanc with ⟨ρ, _, _, hρ⟩
    have hrat : L.ratios ⟨0, by rw [partitionToOrbital_features_length]; omega⟩ =
        L.ratios ⟨1, by rw [partitionToOrbital_features_length]; omega⟩ := by
      rw [hρ, hρ]
    exact partitionToOrbital_no l .uniformFree L hrat hlen

/-- **Theorem 4.9 (Variant 2: `C^free O^free S_≢ A_≡^locked`, `paper.md:194`)**:
For every fixed uniform anchor ratio `ρ ∈ [0, 1]`, deciding whether an instance of
`C^free O^free S_≢ A_≡^locked` (at ratio `ρ`) admits a crossing-free orbital labeling of total
leader length at most `k` is `Cslib.Complexity.NPHard`. -/
theorem theorem_4_9_uniformLocked (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    NPHard encOrbitalDecisionInstance (OrbitalDecisionUniformLocked ρ hρ0 hρ1) := by
  refine Partition_npHard.trans ⟨partitionToOrbital, computableInPolyTime_partitionToOrbital, ?_⟩
  intro l
  rw [mem_orbitalDecisionUniformLocked_iff]
  constructor
  · intro hpart
    refine ⟨partitionToOrbital_wellFormed l, ?_⟩
    exact partitionToOrbital_yes l hpart hρ0 hρ1 (.uniformLocked ρ hρ0 hρ1) rfl
  · rintro ⟨hwf, L, hval, hlen⟩
    have hcosa := (RawLabeling.satisfiesCOSA_iff L).mp ((isValidLabeling_iff _ L).mp hval).1
    have hρ := hcosa.2.2
    rw [OrbitalDecisionInstance.toOrbitalInstance_anchorMode] at hρ
    have hrat : L.ratios ⟨0, by rw [partitionToOrbital_features_length]; omega⟩ =
        L.ratios ⟨1, by rw [partitionToOrbital_features_length]; omega⟩ := by
      rw [hρ, hρ]
    exact partitionToOrbital_no l (.uniformLocked ρ hρ0 hρ1) L hrat hlen

/-- **Theorem 4.9 (Variant 3: `C^free O^free S_≢ A_≢^locked`, `paper.md:194`)**:
Deciding whether an instance of `C^free O^free S_≢ A_≢^locked` admits a crossing-free orbital
labeling of total leader length at most `k` is `Cslib.Complexity.NPHard`. -/
theorem theorem_4_9_nonUniformLocked :
    NPHard encOrbitalDecisionLockedInstance OrbitalDecisionNonUniformLocked := by
  refine Partition_npHard.trans
    ⟨partitionToOrbitalLocked, computableInPolyTime_partitionToOrbitalLocked, ?_⟩
  intro l
  rw [mem_orbitalDecisionNonUniformLocked_iff]
  let hwfL := partitionToOrbitalLocked_wellFormed l
  let hwfU := partitionToOrbital_wellFormed l
  have hlen_eq : (partitionToOrbitalLocked l).features.length =
      (partitionToOrbital l).features.length := by
    rw [partitionToOrbitalLocked_features, List.length_map]
  let ancHalf : AnchorMode (partitionToOrbital l).features.length :=
    .nonUniformLocked (fun _ => (1 : ℝ) / 2) (fun _ => by norm_num) (fun _ => by norm_num)
  let instL := (partitionToOrbitalLocked l).toOrbitalInstance hwfL
  let instU := (partitionToOrbital l).toOrbitalInstance hwfU ancHalf
  have hW_eq : ((partitionToOrbitalLocked l).features.map (·.labelWeight)).sum =
      ((partitionToOrbital l).features.map (·.labelWeight)).sum := by
    rw [partitionToOrbitalLocked_features, List.map_map]
    rfl
  have hf_eq : ∀ (j : Fin (partitionToOrbitalLocked l).features.length),
      let j' : Fin (partitionToOrbital l).features.length := ⟨j.val, by omega⟩
      (partitionToOrbitalLocked l).features[j] =
        OrbitalLockedFeatureInput.mk
          ((partitionToOrbital l).features[j']).x
          ((partitionToOrbital l).features[j']).y
          ((partitionToOrbital l).features[j']).labelWeight 1 2 := by
    intro j j'
    simp [partitionToOrbitalLocked_features, j']
  have hrad_disk : instL.disk.radius = instU.disk.radius := by
    dsimp only [instL, instU]
    rw [OrbitalDecisionLockedInstance.toOrbitalInstance_disk_radius,
      OrbitalDecisionInstance.toOrbitalInstance_disk_radius, partitionToOrbitalLocked_radius]
  have hcenter_disk : instL.disk.center = instU.disk.center := by
    dsimp only [instL, instU]
    rw [OrbitalDecisionLockedInstance.toOrbitalInstance_disk_center,
      OrbitalDecisionInstance.toOrbitalInstance_disk_center]
  have hcirc_disk : instL.disk.circumference = instU.disk.circumference := by
    dsimp only [instL, instU]
    rw [OrbitalDecisionLockedInstance.toOrbitalInstance_disk_circumference,
      OrbitalDecisionInstance.toOrbitalInstance_disk_circumference, partitionToOrbitalLocked_radius]
  have hfeat_rad : ∀ j : Fin (partitionToOrbitalLocked l).features.length,
      (instL.features j).radius = (instU.features ⟨j.val, by omega⟩).radius := by
    intro j
    dsimp only [instL, instU]
    rw [OrbitalDecisionLockedInstance.toOrbitalInstance_features_radius,
      OrbitalDecisionInstance.toOrbitalInstance_features_radius, hf_eq j]
  have hfeat_ang : ∀ j : Fin (partitionToOrbitalLocked l).features.length,
      (instL.features j).angle = (instU.features ⟨j.val, by omega⟩).angle := by
    intro j
    dsimp only [instL, instU]
    rw [OrbitalDecisionLockedInstance.toOrbitalInstance_features_angle,
      OrbitalDecisionInstance.toOrbitalInstance_features_angle, hf_eq j]
  have hfeat_ll : ∀ j : Fin (partitionToOrbitalLocked l).features.length,
      (instL.features j).labelLen = (instU.features ⟨j.val, by omega⟩).labelLen := by
    intro j
    dsimp only [instL, instU]
    rw [OrbitalDecisionLockedInstance.toOrbitalInstance_features_labelLen,
      OrbitalDecisionInstance.toOrbitalInstance_features_labelLen,
      partitionToOrbitalLocked_radius, hW_eq, hf_eq j]
  have hratio_half : ∀ j : Fin (partitionToOrbitalLocked l).features.length,
      ((partitionToOrbitalLocked l).features[j].anchorNum : ℝ) /
        ((partitionToOrbitalLocked l).features[j].anchorDen : ℝ) = (1 : ℝ) / 2 := by
    intro j
    rw [hf_eq j]; norm_num
  constructor
  · intro hpart
    obtain ⟨L, hval, hlen⟩ := partitionToOrbital_yes l hpart (by norm_num) (by norm_num)
      ancHalf (fun _ => rfl)
    let e : Fin (partitionToOrbitalLocked l).features.length ≃
        Fin (partitionToOrbital l).features.length := finCongr hlen_eq
    let L' : RawLabeling instL :=
      { baseAngle := L.baseAngle
        order := e.trans (L.order.trans e.symm)
        ratios := fun j => L.ratios (e j)
        ratios_nonneg := fun j => L.ratios_nonneg (e j)
        ratios_le_one := fun j => L.ratios_le_one (e j)
        dirs := fun j => L.dirs (e j) }
    have hval_split := (isValidLabeling_iff _ L).mp hval
    have hcosa_L := (RawLabeling.satisfiesCOSA_iff L).mp hval_split.1
    have hcf_L := (RawLabeling.isCrossingFree_iff L).mp hval_split.2
    have hspan_e : ∀ j, instL.labelAngleSpan j = instU.labelAngleSpan (e j) := by
      intro j
      rw [OrbitalInstance.labelAngleSpan_eq, OrbitalInstance.labelAngleSpan_eq,
        hcirc_disk, hfeat_ll j]
      rfl
    have hport_e : ∀ j, L'.portAngle j = L.portAngle (e j) := by
      intro j
      rw [RawLabeling.portAngle_eq, RawLabeling.portAngle_eq,
        RawLabeling.labelStartAngle_eq, RawLabeling.labelStartAngle_eq,
        OrbitalInstance.prefixAngle_eq, OrbitalInstance.prefixAngle_eq, hspan_e j]
      dsimp only [L']
      congr 2
      have hsymm : (e.trans (L.order.trans e.symm)).symm j = e.symm (L.order.symm (e j)) := by
        apply (e.trans (L.order.trans e.symm)).injective
        simp [Equiv.apply_symm_apply]
      rw [hsymm]
      refine Finset.sum_bij (fun k _ => e k) ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        simpa [e] using hk
      · intro k hk
        refine ⟨e.symm k, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        simpa [e] using hk
      · intro k _
        rw [hspan_e]
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
        rfl
    have hlead_trace_e : ∀ j, (L'.leader j).trace = (L.leader (e j)).trace ∧
        (L'.leader j).length = (L.leader (e j)).length := by
      intro j
      have hr : (instL.features j).radius = (instU.features (e j)).radius := hfeat_rad j
      have hφ : (instL.features j).angle = (instU.features (e j)).angle := hfeat_ang j
      have horb : (L'.leader j).orbitalAngle = (L.leader (e j)).orbitalAngle := by
        rw [Leader.orbitalAngle_eq, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
          RawLabeling.leader_portAngle, RawLabeling.leader_dir, RawLabeling.leader_dir,
          hport_e j, hφ]
      refine ⟨?_, ?_⟩
      · rw [Leader.trace_eq, Leader.trace_eq, Leader.bendPoint_eq, Leader.bendPoint_eq,
          Leader.portPoint_eq, Leader.portPoint_eq, RawLabeling.leader_portAngle,
          RawLabeling.leader_portAngle, RawLabeling.leader_dir, RawLabeling.leader_dir,
          hport_e j, hφ, hr, horb, hcenter_disk, hrad_disk]
      · rw [Leader.length_eq, Leader.length_eq, leaderLengthFn_eq, leaderLengthFn_eq,
          hr, horb, hrad_disk]
    refine ⟨hwfL, L', (isValidLabeling_iff _ L').mpr ⟨?_, ?_⟩, ?_⟩
    · rw [RawLabeling.satisfiesCOSA_iff,
        OrbitalDecisionLockedInstance.toOrbitalInstance_candMode,
        OrbitalDecisionLockedInstance.toOrbitalInstance_orderMode,
        OrbitalDecisionLockedInstance.toOrbitalInstance_anchorMode]
      refine ⟨trivial, trivial, ?_⟩
      intro j
      dsimp only [L']
      rw [hratio_half j]
      have hanc_L := hcosa_L.2.2
      rw [OrbitalDecisionInstance.toOrbitalInstance_anchorMode] at hanc_L
      exact hanc_L (e j)
    · rw [RawLabeling.isCrossingFree_iff]
      intro a b hab
      rw [(hlead_trace_e a).1, (hlead_trace_e b).1]
      exact hcf_L (e a) (e b) (e.injective.ne hab)
    · rw [RawLabeling.totalLength_eq, partitionToOrbitalLocked_budget]
      have hsum_eq : ∑ j, (L'.leader j).length = L.totalLength := by
        rw [RawLabeling.totalLength_eq]
        exact Fintype.sum_equiv e _ _ fun j => (hlead_trace_e j).2
      rw [hsum_eq]
      exact hlen
  · rintro ⟨hwf', L', hval', hlen'⟩
    have hwf_eq : hwf' = hwfL := Subsingleton.elim _ _
    subst hwf_eq
    let e : Fin (partitionToOrbital l).features.length ≃
        Fin (partitionToOrbitalLocked l).features.length := (finCongr hlen_eq).symm
    let L : RawLabeling instU :=
      { baseAngle := L'.baseAngle
        order := e.trans (L'.order.trans e.symm)
        ratios := fun j => L'.ratios (e j)
        ratios_nonneg := fun j => L'.ratios_nonneg (e j)
        ratios_le_one := fun j => L'.ratios_le_one (e j)
        dirs := fun j => L'.dirs (e j) }
    have hcosa' := (RawLabeling.satisfiesCOSA_iff L').mp ((isValidLabeling_iff _ L').mp hval').1
    have hspan_e : ∀ j, instU.labelAngleSpan j = instL.labelAngleSpan (e j) := by
      intro j
      rw [OrbitalInstance.labelAngleSpan_eq, OrbitalInstance.labelAngleSpan_eq, hcirc_disk]
      have hll := hfeat_ll (e j)
      have hej : (⟨(e j).val, by omega⟩ : Fin (partitionToOrbital l).features.length) = j :=
        Fin.ext (by simp [e])
      rw [hej] at hll
      rw [hll]
    have hport_e : ∀ j, L.portAngle j = L'.portAngle (e j) := by
      intro j
      rw [RawLabeling.portAngle_eq, RawLabeling.portAngle_eq,
        RawLabeling.labelStartAngle_eq, RawLabeling.labelStartAngle_eq,
        OrbitalInstance.prefixAngle_eq, OrbitalInstance.prefixAngle_eq, hspan_e j]
      dsimp only [L]
      congr 2
      have hsymm : (e.trans (L'.order.trans e.symm)).symm j = e.symm (L'.order.symm (e j)) := by
        apply (e.trans (L'.order.trans e.symm)).injective
        simp [Equiv.apply_symm_apply]
      rw [hsymm]
      refine Finset.sum_bij (fun k _ => e k) ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        simpa [e] using hk
      · intro k hk
        refine ⟨e.symm k, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        simpa [e] using hk
      · intro k _
        rw [hspan_e]
        simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
        rfl
    have hlen_e : ∀ j, (L.leader j).length = (L'.leader (e j)).length := by
      intro j
      have hej : (⟨(e j).val, by omega⟩ : Fin (partitionToOrbital l).features.length) = j :=
        Fin.ext (by simp [e])
      have hr : (instU.features j).radius = (instL.features (e j)).radius := by
        have h := hfeat_rad (e j); rw [hej] at h; exact h.symm
      have hφ : (instU.features j).angle = (instL.features (e j)).angle := by
        have h := hfeat_ang (e j); rw [hej] at h; exact h.symm
      rw [Leader.length_eq, Leader.length_eq, leaderLengthFn_eq, leaderLengthFn_eq,
        Leader.orbitalAngle_eq, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
        RawLabeling.leader_portAngle, RawLabeling.leader_dir, RawLabeling.leader_dir,
        hport_e j, hr, hφ, hrad_disk]
    have htot : L.totalLength = L'.totalLength := by
      rw [RawLabeling.totalLength_eq, RawLabeling.totalLength_eq]
      exact Fintype.sum_equiv e _ _ hlen_e
    have hrat : L.ratios ⟨0, by rw [partitionToOrbital_features_length]; omega⟩ =
        L.ratios ⟨1, by rw [partitionToOrbital_features_length]; omega⟩ := by
      dsimp only [L]
      have hanc' := hcosa'.2.2
      rw [OrbitalDecisionLockedInstance.toOrbitalInstance_anchorMode] at hanc'
      have h0 := hanc' (e ⟨0, by rw [partitionToOrbital_features_length]; omega⟩)
      have h1 := hanc' (e ⟨1, by rw [partitionToOrbital_features_length]; omega⟩)
      dsimp only at h0 h1
      rw [hratio_half] at h0 h1
      rw [h0, h1]
    rw [partitionToOrbitalLocked_budget] at hlen'
    exact partitionToOrbital_no l ancHalf L hrat (by rw [htot]; exact hlen')

/-! ### Formalization Note Witness: Odd-Sum Factor-of-2 Oversight in `paper.md:196–210` -/

/-- The literal `paper.md:196–210` construction on the odd-sum NO-instance `X = [1, 2]` (`S = 3`,
`n = 2`): circumference `C = S + 2 = 5` (disk radius `R = 5 / (2π)`), `p_U` and `p_D` with label
length `1` at radii `r_U = 11 / (8π)` and `r_D = 11 / (8π) + 1 / 1000` (both strictly exceeding the
paper's threshold `(S + 2) / (4π) = 5 / (4π)`), and inner features `p_1, p_2` at exact paper
coordinates `(0, i / (4π n²)) = (0, 1 / (16π)), (0, 2 / (16π))` with label lengths `1, 2`. -/
noncomputable def oddSumCounterexampleInstance : OrbitalInstance 4 where
  disk := ⟨0, 5, by norm_num⟩
  features := fun i =>
    match i with
    | ⟨0, _⟩ => ⟨11 / (8 * Real.pi), Real.pi / 2, 1,
        div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos), by
          rw [Disk.radius_eq]
          change 11 / (8 * Real.pi) ≤ 5 / (2 * Real.pi)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith [Real.pi_pos],
        by norm_num⟩
    | ⟨1, _⟩ => ⟨11 / (8 * Real.pi) + 1 / 1000, -(Real.pi / 2), 1,
        by positivity, by
          rw [Disk.radius_eq]
          change 11 / (8 * Real.pi) + 1 / 1000 ≤ 5 / (2 * Real.pi)
          have hpi4 : Real.pi < 4 := Real.pi_lt_four
          have h1 : 11 / (8 * Real.pi) + 1 / 1000 ≤ 5 / (2 * Real.pi) ↔
              (11 * 1000 + 8 * Real.pi) / (8000 * Real.pi) ≤ 20000 / (8000 * Real.pi) := by
            constructor <;> intro h <;> (field_simp [Real.pi_pos.ne'] at h ⊢; linarith)
          rw [h1]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity),
        by norm_num⟩
    | ⟨2, _⟩ => ⟨1 / (16 * Real.pi), Real.pi / 2, 1,
        div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos), by
          rw [Disk.radius_eq]
          change 1 / (16 * Real.pi) ≤ 5 / (2 * Real.pi)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith [Real.pi_pos],
        by norm_num⟩
    | ⟨3, _⟩ => ⟨2 / (16 * Real.pi), Real.pi / 2, 2,
        div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos), by
          rw [Disk.radius_eq]
          change 2 / (16 * Real.pi) ≤ 5 / (2 * Real.pi)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith [Real.pi_pos],
        by norm_num⟩
  sum_labelLen := by
    simp only [Fin.sum_univ_four]
    norm_num
  candMode := .free
  orderMode := .free
  sizeMode := .nonUniform
  size_compat := by simp
  anchorMode := .uniformLocked (1 / 2) (by norm_num) (by norm_num)

/-- **Formalization Note (`paper.md:196–210`)**:
For the NO-instance `X = [1, 2] ∉ Partition` (odd sum `S = 3`), the literal parameter choice in
`paper.md:196–210` (`C = S + 2 = 5`, `λ(p_U) = λ(p_D) = 1`, `r_U, r_D > (S + 2) / (4π) = 5 / (4π)`,
`p_i = (0, i / (4π n²))`, `k = L_radial + 1 / 2`) nevertheless admits a valid crossing-free orbital
labeling whose total leader length is strictly less than `L_radial + 1 / 2`, since `|A - B| = 1`
gives `θ_U + θ_D = π / (S + 2) = π / 5` rather than `2π / (S + 2) = 2π / 5`. -/
theorem theorem_4_9_odd_sum_counterexample :
    [1, 2] ∉ Partition ∧
    (oddSumCounterexampleInstance.features 0).radius > 5 / (4 * Real.pi) ∧
    (oddSumCounterexampleInstance.features 1).radius > 5 / (4 * Real.pi) ∧
    ∃ L : RawLabeling oddSumCounterexampleInstance,
      IsValidLabeling oddSumCounterexampleInstance L ∧
      L.totalLength <
        (∑ j : Fin 4, (oddSumCounterexampleInstance.disk.radius -
          (oddSumCounterexampleInstance.features j).radius)) + 1 / 2 := by
  have htwoPi : twoPi = 2 * Real.pi := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_Partition_iff_sublist]
    rintro ⟨s, hs, hsum⟩
    have h3 : ([1, 2] : List ℕ).sum = 3 := by decide
    omega
  · change 11 / (8 * Real.pi) > 5 / (4 * Real.pi)
    rw [gt_iff_lt, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith [Real.pi_pos]
  · change 11 / (8 * Real.pi) + 1 / 1000 > 5 / (4 * Real.pi)
    have h1 : 5 / (4 * Real.pi) < 11 / (8 * Real.pi) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith [Real.pi_pos]
    linarith
  · let ord : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    have hord0 : ord 0 = 0 := by decide
    have hord1 : ord 1 = 2 := by decide
    have hord2 : ord 2 = 1 := by decide
    let L : RawLabeling oddSumCounterexampleInstance :=
      { baseAngle := 2 * Real.pi / 5
        order := ord
        ratios := fun _ => 1 / 2
        ratios_nonneg := fun _ => by norm_num
        ratios_le_one := fun _ => by norm_num
        dirs := fun i => match i with
          | ⟨0, _⟩ => .ccw
          | ⟨1, _⟩ => .cw
          | ⟨2, _⟩ => .ccw
          | ⟨3, _⟩ => .cw }
    have hspan : ∀ j : Fin 4, oddSumCounterexampleInstance.labelAngleSpan j =
        2 * Real.pi / 5 * (oddSumCounterexampleInstance.features j).labelLen := by
      intro j
      rw [OrbitalInstance.labelAngleSpan_eq]
      change twoPi * _ / 5 = _
      rw [htwoPi]; ring
    have hp0 : L.portAngle 0 = 3 * Real.pi / 5 := by
      rw [RawLabeling.portAngle_eq, RawLabeling.labelStartAngle_eq, OrbitalInstance.prefixAngle_eq]
      have hs : ord.symm 0 = 0 := by decide
      rw [hs, show (Finset.univ.filter fun j : Fin 4 => j.val < (0 : Fin 4).val) = ∅ from by decide,
        Finset.sum_empty, hspan 0]
      change 2 * Real.pi / 5 + 0 + (1 / 2) * (2 * Real.pi / 5 * 1) = _
      ring
    have hp2 : L.portAngle 2 = Real.pi := by
      rw [RawLabeling.portAngle_eq, RawLabeling.labelStartAngle_eq, OrbitalInstance.prefixAngle_eq]
      have hs : ord.symm 2 = 1 := by decide
      rw [hs, show (Finset.univ.filter fun j : Fin 4 => j.val < (1 : Fin 4).val) = {0} from by
        decide, Finset.sum_singleton, hord0, hspan 0, hspan 2]
      change 2 * Real.pi / 5 + 2 * Real.pi / 5 * 1 + (1 / 2) * (2 * Real.pi / 5 * 1) = _
      ring
    have hp1 : L.portAngle 1 = 7 * Real.pi / 5 := by
      rw [RawLabeling.portAngle_eq, RawLabeling.labelStartAngle_eq, OrbitalInstance.prefixAngle_eq]
      have hs : ord.symm 1 = 2 := by decide
      rw [hs, show (Finset.univ.filter fun j : Fin 4 => j.val < (2 : Fin 4).val) = {0, 1} from by
        decide, Finset.sum_pair (by decide), hord0, hord1, hspan 0, hspan 2, hspan 1]
      change 2 * Real.pi / 5 + (2 * Real.pi / 5 * 1 + 2 * Real.pi / 5 * 1) +
        (1 / 2) * (2 * Real.pi / 5 * 1) = _
      ring
    have hp3 : L.portAngle 3 = 2 * Real.pi := by
      rw [RawLabeling.portAngle_eq, RawLabeling.labelStartAngle_eq, OrbitalInstance.prefixAngle_eq]
      have hs : ord.symm 3 = 3 := by decide
      rw [hs, show (Finset.univ.filter fun j : Fin 4 => j.val < (3 : Fin 4).val) = {0, 1, 2} from by
        decide, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        hord0, hord1, hord2, hspan 0, hspan 2, hspan 1, hspan 3]
      change 2 * Real.pi / 5 +
        (2 * Real.pi / 5 * 1 + (2 * Real.pi / 5 * 1 + 2 * Real.pi / 5 * 1)) +
        (1 / 2) * (2 * Real.pi / 5 * 2) = _
      ring
    have horb0 : (L.leader 0).orbitalAngle = Real.pi / 10 := by
      rw [Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, RawLabeling.leader_dir, hp0]
      change directedAngle .ccw (Real.pi / 2) (3 * Real.pi / 5) = Real.pi / 10
      rw [directedAngle_ccw, ccwDist_eq_wrapAngle,
        show 3 * Real.pi / 5 - Real.pi / 2 = Real.pi / 10 by ring,
        wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith [Real.pi_pos])]
    have horb1 : (L.leader 1).orbitalAngle = Real.pi / 10 := by
      rw [Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, RawLabeling.leader_dir, hp1]
      change directedAngle .cw (-(Real.pi / 2)) (7 * Real.pi / 5) = Real.pi / 10
      rw [directedAngle_cw, cwDist_eq_wrapAngle,
        show -(Real.pi / 2) - 7 * Real.pi / 5 = Real.pi / 10 - twoPi by rw [htwoPi]; ring,
        wrapAngle_sub_twoPi,
        wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith [Real.pi_pos])]
    have horb2 : (L.leader 2).orbitalAngle = Real.pi / 2 := by
      rw [Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, RawLabeling.leader_dir, hp2]
      change directedAngle .ccw (Real.pi / 2) Real.pi = Real.pi / 2
      rw [directedAngle_ccw, ccwDist_eq_wrapAngle,
        show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
        wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith [Real.pi_pos])]
    have horb3 : (L.leader 3).orbitalAngle = Real.pi / 2 := by
      rw [Leader.orbitalAngle_eq, RawLabeling.leader_portAngle, RawLabeling.leader_dir, hp3]
      change directedAngle .cw (Real.pi / 2) (2 * Real.pi) = Real.pi / 2
      rw [directedAngle_cw, cwDist_eq_wrapAngle,
        show Real.pi / 2 - 2 * Real.pi = Real.pi / 2 - twoPi by rw [htwoPi],
        wrapAngle_sub_twoPi,
        wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith [Real.pi_pos])]
    have hw0 : wrapAngle (L.portAngle 0) = 3 * Real.pi / 5 := by
      rw [hp0, wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith [Real.pi_pos])]
    have hw1 : wrapAngle (L.portAngle 1) = 7 * Real.pi / 5 := by
      rw [hp1, wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith [Real.pi_pos])]
    have hw2 : wrapAngle (L.portAngle 2) = Real.pi := by
      rw [hp2, wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith [Real.pi_pos])]
    have hw3 : wrapAngle (L.portAngle 3) = 0 := by
      rw [hp3, show 2 * Real.pi = 0 + twoPi by rw [htwoPi]; ring,
        wrapAngle_add_twoPi, wrapAngle_zero]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hr_order : (oddSumCounterexampleInstance.features 2).radius <
        (oddSumCounterexampleInstance.features 3).radius ∧
        (oddSumCounterexampleInstance.features 3).radius <
        (oddSumCounterexampleInstance.features 0).radius ∧
        (oddSumCounterexampleInstance.features 0).radius <
        (oddSumCounterexampleInstance.features 1).radius := by
      refine ⟨?_, ?_, by change 11 / (8 * Real.pi) < 11 / (8 * Real.pi) + 1 / 1000; norm_num⟩
      · change 1 / (16 * Real.pi) < 2 / (16 * Real.pi)
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith [Real.pi_pos]
      · change 2 / (16 * Real.pi) < 11 / (8 * Real.pi)
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith [Real.pi_pos]
    have hcf : L.IsCrossingFree := by
      rw [RawLabeling.isCrossingFree_iff]
      have hfin4 : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ i : Fin 4, P i := by
        intro P h0 h1 h2 h3 i; fin_cases i <;> assumption
      have hpair_disj : ∀ a b : Fin 4,
          (oddSumCounterexampleInstance.features a).radius <
            (oddSumCounterexampleInstance.features b).radius →
          wrapAngle (L.portAngle a) ≠ wrapAngle (L.portAngle b) →
          ¬ directedAngle (L.dirs b) (oddSumCounterexampleInstance.features b).angle
              (L.portAngle a) ≤ (L.leader b).orbitalAngle →
          Disjoint (L.leader a).trace (L.leader b).trace := by
        intro a b hlt hne hnot
        rw [disjoint_leaderTrace_iff_of_ne_radius hlt.ne]
        refine ⟨?_, fun h => absurd h (not_lt.mpr hlt.le), fun _ => ?_⟩
        · rw [RawLabeling.leader_portAngle, RawLabeling.leader_portAngle]; exact hne
        · rw [RawLabeling.leader_portAngle, RawLabeling.leader_dir, onArc_iff]; exact hnot
      have h01 : Disjoint (L.leader 0).trace (L.leader 1).trace := by
        refine hpair_disj 0 1 hr_order.2.2 (by rw [hw0, hw1]; linarith) ?_
        rw [horb1, hp0]
        change ¬ directedAngle .cw (-(Real.pi / 2)) (3 * Real.pi / 5) ≤ Real.pi / 10
        rw [directedAngle_cw, cwDist_eq_wrapAngle,
          show -(Real.pi / 2) - 3 * Real.pi / 5 = 9 * Real.pi / 10 - twoPi by rw [htwoPi]; ring,
          wrapAngle_sub_twoPi,
          wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith [Real.pi_pos])]
        linarith
      have h20 : Disjoint (L.leader 2).trace (L.leader 0).trace := by
        refine hpair_disj 2 0 (hr_order.1.trans hr_order.2.1) (by rw [hw2, hw0]; linarith) ?_
        rw [horb0, hp2]
        change ¬ directedAngle .ccw (Real.pi / 2) Real.pi ≤ Real.pi / 10
        rw [directedAngle_ccw, ccwDist_eq_wrapAngle,
          show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
          wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith [Real.pi_pos])]
        linarith
      have h21 : Disjoint (L.leader 2).trace (L.leader 1).trace := by
        refine hpair_disj 2 1 ((hr_order.1.trans hr_order.2.1).trans hr_order.2.2)
          (by rw [hw2, hw1]; linarith) ?_
        rw [horb1, hp2]
        change ¬ directedAngle .cw (-(Real.pi / 2)) Real.pi ≤ Real.pi / 10
        rw [directedAngle_cw, cwDist_eq_wrapAngle,
          show -(Real.pi / 2) - Real.pi = Real.pi / 2 - twoPi by rw [htwoPi]; ring,
          wrapAngle_sub_twoPi,
          wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith [Real.pi_pos])]
        linarith
      have h23 : Disjoint (L.leader 2).trace (L.leader 3).trace := by
        refine hpair_disj 2 3 hr_order.1 (by rw [hw2, hw3]; linarith) ?_
        rw [horb3, hp2]
        change ¬ directedAngle .cw (Real.pi / 2) Real.pi ≤ Real.pi / 2
        rw [directedAngle_cw, cwDist_eq_wrapAngle,
          show Real.pi / 2 - Real.pi = 3 * Real.pi / 2 - twoPi by rw [htwoPi]; ring,
          wrapAngle_sub_twoPi,
          wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith [Real.pi_pos])]
        linarith
      have h30 : Disjoint (L.leader 3).trace (L.leader 0).trace := by
        refine hpair_disj 3 0 hr_order.2.1 (by rw [hw3, hw0]; linarith) ?_
        rw [horb0, hp3]
        change ¬ directedAngle .ccw (Real.pi / 2) (2 * Real.pi) ≤ Real.pi / 10
        rw [directedAngle_ccw, ccwDist_eq_wrapAngle,
          show 2 * Real.pi - Real.pi / 2 = 3 * Real.pi / 2 by ring,
          wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith [Real.pi_pos])]
        linarith
      have h31 : Disjoint (L.leader 3).trace (L.leader 1).trace := by
        refine hpair_disj 3 1 (hr_order.2.1.trans hr_order.2.2) (by rw [hw3, hw1]; linarith) ?_
        rw [horb1, hp3]
        change ¬ directedAngle .cw (-(Real.pi / 2)) (2 * Real.pi) ≤ Real.pi / 10
        rw [directedAngle_cw, cwDist_eq_wrapAngle,
          show -(Real.pi / 2) - 2 * Real.pi = 3 * Real.pi / 2 - twoPi - twoPi by
            rw [htwoPi]; ring,
          wrapAngle_sub_twoPi, wrapAngle_sub_twoPi,
          wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith [Real.pi_pos])]
        linarith
      intro a b hab
      revert hab b
      refine hfin4 (P := fun a => ∀ b : Fin 4, a ≠ b →
          Disjoint (L.leader a).trace (L.leader b).trace) ?_ ?_ ?_ ?_ a
      · intro b
        refine hfin4 (P := fun b => (0 : Fin 4) ≠ b →
            Disjoint (L.leader 0).trace (L.leader b).trace)
          (fun h => absurd rfl h) (fun _ => h01) (fun _ => h20.symm) (fun _ => h30.symm) b
      · intro b
        refine hfin4 (P := fun b => (1 : Fin 4) ≠ b →
            Disjoint (L.leader 1).trace (L.leader b).trace)
          (fun _ => h01.symm) (fun h => absurd rfl h) (fun _ => h21.symm) (fun _ => h31.symm) b
      · intro b
        refine hfin4 (P := fun b => (2 : Fin 4) ≠ b →
            Disjoint (L.leader 2).trace (L.leader b).trace)
          (fun _ => h20) (fun _ => h21) (fun h => absurd rfl h) (fun _ => h23) b
      · intro b
        refine hfin4 (P := fun b => (3 : Fin 4) ≠ b →
            Disjoint (L.leader 3).trace (L.leader b).trace)
          (fun _ => h30) (fun _ => h31) (fun _ => h23.symm) (fun h => absurd rfl h) b
    refine ⟨L, (isValidLabeling_iff _ L).mpr ⟨(RawLabeling.satisfiesCOSA_iff L).mpr
      ⟨trivial, trivial, fun _ => rfl⟩, hcf⟩, ?_⟩
    have hsplit : L.totalLength =
        (∑ j : Fin 4, (oddSumCounterexampleInstance.disk.radius -
          (oddSumCounterexampleInstance.features j).radius)) +
        (∑ j : Fin 4, (oddSumCounterexampleInstance.features j).radius *
          (L.leader j).orbitalAngle) := by
      rw [RawLabeling.totalLength_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [Leader.length_eq, leaderLengthFn_eq]
    rw [hsplit]
    have horb_lt : ∑ j : Fin 4, (oddSumCounterexampleInstance.features j).radius *
        (L.leader j).orbitalAngle < 1 / 2 := by
      rw [Fin.sum_univ_four, horb0, horb1, horb2, horb3]
      change (11 / (8 * Real.pi)) * (Real.pi / 10) +
        (11 / (8 * Real.pi) + 1 / 1000) * (Real.pi / 10) +
        (1 / (16 * Real.pi)) * (Real.pi / 2) + (2 / (16 * Real.pi)) * (Real.pi / 2) < 1 / 2
      have ht0 : (11 / (8 * Real.pi)) * (Real.pi / 10) = 11 / 80 := by
        field_simp [Real.pi_pos.ne']; norm_num
      have ht1 : (11 / (8 * Real.pi) + 1 / 1000) * (Real.pi / 10) =
          11 / 80 + Real.pi / 10000 := by
        field_simp [Real.pi_pos.ne']; ring
      have ht2 : (1 / (16 * Real.pi)) * (Real.pi / 2) = 1 / 32 := by
        field_simp [Real.pi_pos.ne']; norm_num
      have ht3 : (2 / (16 * Real.pi)) * (Real.pi / 2) = 2 / 32 := by
        field_simp [Real.pi_pos.ne']; norm_num
      rw [ht0, ht1, ht2, ht3]
      linarith
    linarith

end Papers.arxiv_2403_19052
