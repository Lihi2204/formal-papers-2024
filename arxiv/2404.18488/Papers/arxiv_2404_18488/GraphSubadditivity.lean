module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingting Zhu, Xiongtao Zhang, "Emergent
   dynamics of the inertial Kuramoto model with frustration on a locally coupled graph",
   arXiv:2404.18488, https://arxiv.org/abs/2404.18488v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tingting Zhu and Xiongtao Zhang,
"Emergent dynamics of the inertial Kuramoto model with frustration on a locally coupled graph",
arXiv:2404.18488 (v1), https://arxiv.org/abs/2404.18488v1 (Nonlinearity, 2025-09-09,
DOI: https://doi.org/10.1088/1361-6544/adfff4). Original paper copyright (c) 2024 Tingting Zhu and
Xiongtao Zhang, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors or copyright
holders is implied. See Papers/arxiv_2404_18488/README.md.
-/

public import Papers.arxiv_2404_18488.Defs

/-!
# Graph-Connected Phase-Sine and Frequency-Difference Subadditivity

Dissipative subadditivity estimates over directed positive-weight edges of a symmetric connected
interaction network for monotone (and permutation-sorted) oscillator phase and frequency
configurations.

## Main declarations

- **Trigonometric subadditivity on $[0, \pi]$ and $[-\pi, 0]$**:
  `sin_add_le_sin_add_sin`, `sin_sub_add_sin_sub_le`.
- **Permutation invariance of symmetric connected graphs**:
  `instDecidableMemPosEdgeSet`, `isSymmetricConnectedGraph_submatrix`.
- **Phase-sine graph subadditivity**:
  `sum_sin_sub_le_neg_sin_oscDiameter_of_lt_pi`, `sin_oscDiameter_le_sum_sin_sub_of_lt_pi`,
  `sum_sin_sub_perm_le_neg_sin_oscDiameter`, `sin_oscDiameter_le_sum_sin_sub_perm`,
  `phase_sine_subadditivity`.
- **Frequency-difference graph subadditivity**:
  `sum_sub_le_neg_oscDiameter`, `oscDiameter_le_sum_sub`, `sum_sub_perm_le_neg_oscDiameter`,
  `oscDiameter_le_sum_sub_perm`, `freq_diff_subadditivity`.

## Source correspondence

Sections 3, 4, and Appendix of `arXiv:2404.18488v1`:
- Section 3 and Appendix (`\label{path}`–`\label{D-14}`):
  `sin_add_le_sin_add_sin`, `sin_sub_add_sin_sub_le`,
  `sum_sin_sub_le_neg_sin_oscDiameter_of_lt_pi`, `sin_oscDiameter_le_sum_sin_sub_of_lt_pi`,
  `sum_sin_sub_perm_le_neg_sin_oscDiameter`, `sin_oscDiameter_le_sum_sin_sub_perm`,
  `phase_sine_subadditivity`.
- Section 4:
  `sum_sub_le_neg_oscDiameter`, `oscDiameter_le_sum_sub`,
  `sum_sub_perm_le_neg_oscDiameter`, `oscDiameter_le_sum_sub_perm`,
  `freq_diff_subadditivity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_18488

/-! ### Trigonometric subadditivity on $[0, \pi]$ and $[-\pi, 0]$ -/

section TrigSubadditivity

/-- Subadditivity of `Real.sin` on $[0, \pi]$: for $x, y \in [0, \pi]$,
$\sin(x + y) \le \sin x + \sin y$. -/
theorem sin_add_le_sin_add_sin {x y : ℝ} (hx₀ : 0 ≤ x) (hxπ : x ≤ Real.pi)
    (hy₀ : 0 ≤ y) (hyπ : y ≤ Real.pi) :
    Real.sin (x + y) ≤ Real.sin x + Real.sin y := by
  have hsx : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx₀ hxπ
  have hsy : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy₀ hyπ
  have hcx := mul_le_mul_of_nonneg_left (Real.cos_le_one y) hsx
  have hcy := mul_le_mul_of_nonneg_left (Real.cos_le_one x) hsy
  rw [Real.sin_add]
  linarith

/-- Superadditivity of `Real.sin` on $[-\pi, 0]$: for $a, b \in [-\pi, 0]$,
$\sin a + \sin b \le \sin(a + b)$. -/
theorem sin_sub_add_sin_sub_le {a b : ℝ} (haπ : -Real.pi ≤ a) (ha₀ : a ≤ 0)
    (hbπ : -Real.pi ≤ b) (hb₀ : b ≤ 0) :
    Real.sin a + Real.sin b ≤ Real.sin (a + b) := by
  have h := sin_add_le_sin_add_sin (neg_nonneg.mpr ha₀) (neg_le.mpr haπ)
    (neg_nonneg.mpr hb₀) (neg_le.mpr hbπ)
  rw [← neg_add, Real.sin_neg, Real.sin_neg, Real.sin_neg] at h
  linarith

end TrigSubadditivity

/-! ### Permutation invariance and path-reduction helpers -/

section GraphTransport

variable {N : ℕ}

/-- Decidability of directed edge membership `p ∈ posEdgeSet Ψ` from the linear order on `ℝ`. -/
noncomputable instance instDecidableMemPosEdgeSet (Ψ : Matrix (Fin N) (Fin N) ℝ)
    (p : Fin N × Fin N) : Decidable (p ∈ posEdgeSet Ψ) :=
  decidable_of_iff (0 < Ψ p.2 p.1) mem_posEdgeSet_iff.symm

/-- Relabeling vertices by any permutation `σ` preserves `IsSymmetricConnectedGraph`. -/
theorem isSymmetricConnectedGraph_submatrix {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (σ : Equiv.Perm (Fin N)) (hG : IsSymmetricConnectedGraph Ψ) :
    IsSymmetricConnectedGraph (Ψ.submatrix σ σ) := by
  have : NeZero N := hG.neZero
  rw [isSymmetricConnectedGraph_iff]
  refine ⟨hG.two_le, ?_, fun i j ↦ hG.nonneg (σ i) (σ j), ?_⟩
  · ext i j
    exact hG.isSymm.apply (σ i) (σ j)
  · let φ : posWeightGraph Ψ →g posWeightGraph (Ψ.submatrix σ σ) :=
      { toFun := σ.symm
        map_rel' := fun {u v} huv ↦ by
          rw [posWeightGraph_adj] at huv ⊢
          simpa [Matrix.submatrix_apply] using huv }
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨w⟩ := hG.connected (σ x) (σ y)
    exact ⟨(w.map φ).copy (σ.symm_apply_apply x) (σ.symm_apply_apply y)⟩

private lemma oscDiameter_comp_perm (z : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    oscDiameter (z ∘ σ) = oscDiameter z := by
  rw [oscDiameter_def, oscMax_def, oscMin_def, oscDiameter_def, oscMax_def, oscMin_def,
    σ.surjective.range_comp z]

private lemma mem_posEdgeSet_submatrix_iff (Ψ : Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) (p : Fin N × Fin N) :
    p ∈ posEdgeSet (Ψ.submatrix σ σ) ↔ (σ p.1, σ p.2) ∈ posEdgeSet Ψ := by
  rw [mem_posEdgeSet_iff, mem_posEdgeSet_iff, Matrix.submatrix_apply]

private lemma sum_gt_eq_neg_sum_lt {Ψ : Matrix (Fin N) (Fin N) ℝ} (hΨ : Ψ.IsSymm)
    (z : Fin N → ℝ) (f : ℝ → ℝ) (hf : ∀ x, f (-x) = -f x) :
    (∑ i : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j ∧ (j, i) ∈ posEdgeSet Ψ),
        f (z j - z i)) =
    -(∑ i : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i ∧ (j, i) ∈ posEdgeSet Ψ),
        f (z j - z i)) := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hswap : (i, j) ∈ posEdgeSet Ψ ↔ (j, i) ∈ posEdgeSet Ψ :=
    swap_mem_posEdgeSet_iff hΨ (p := (j, i))
  have hodd : f (z i - z j) = -f (z j - z i) := by
    rw [← neg_sub (z j) (z i), hf]
  split_ifs with h1 h2 h2
  · exact hodd
  · exact absurd ⟨h1.1, hswap.mp h1.2⟩ h2
  · exact absurd ⟨h2.1, hswap.mpr h2.2⟩ h1
  · simp

private lemma double_sum_le_walk_sum {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) (g : Fin N × Fin N → ℝ)
    (hg : ∀ j i : Fin N, j < i → g (j, i) ≤ 0) {u v : Fin N}
    {p : (posWeightGraph Ψ).Walk u v} (hp : p.IsPath) :
    ∑ i : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i ∧ (j, i) ∈ posEdgeSet Ψ), g (j, i) ≤
      (p.darts.map fun d ↦ g (min d.fst d.snd, max d.fst d.snd)).sum := by
  let ordPair : (posWeightGraph Ψ).Dart → Fin N × Fin N := fun d ↦
    (min d.fst d.snd, max d.fst d.snd)
  have hedge : (p.darts.map ordPair).map (fun q : Fin N × Fin N ↦ s(q.1, q.2)) = p.edges := by
    rw [List.map_map, SimpleGraph.Walk.edges_eq_map_darts]
    refine List.map_congr_left fun d _ ↦ ?_
    rcases le_total d.fst d.snd with h | h
    · simp only [Function.comp_apply, ordPair, min_eq_left h, max_eq_right h,
        SimpleGraph.Dart.sym2Mk_fst_snd]
    · simp only [Function.comp_apply, ordPair, min_eq_right h, max_eq_left h]
      rw [Sym2.eq_swap]
      exact d.sym2Mk_fst_snd
  have hnodup : (p.darts.map ordPair).Nodup := List.Nodup.of_map _ (hedge ▸ hp.edges_nodup)
  let E_lt : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun q : Fin N × Fin N ↦ q.1 < q.2 ∧ q ∈ posEdgeSet Ψ
  have hsub : (p.darts.map ordPair).toFinset ⊆ E_lt := by
    intro q hq
    rw [List.mem_toFinset, List.mem_map] at hq
    obtain ⟨d, _, rfl⟩ := hq
    have hadj := (posWeightGraph_adj_of_isSymm hG.isSymm d.fst d.snd).mp d.adj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, min_lt_max.mpr hadj.1, ?_⟩
    rw [mem_posEdgeSet_iff]
    rcases le_total d.fst d.snd with h | h
    · simp only [ordPair, min_eq_left h, max_eq_right h]
      rw [hG.isSymm.apply d.fst d.snd]
      exact hadj.2
    · simp only [ordPair, min_eq_right h, max_eq_left h]
      exact hadj.2
  have hdouble :
      (∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i ∧ (j, i) ∈ posEdgeSet Ψ), g (j, i)) =
      ∑ q ∈ E_lt, g q := by
    dsimp only [E_lt]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  have hle_neg : ∑ q ∈ (p.darts.map ordPair).toFinset, (-g q) ≤ ∑ q ∈ E_lt, (-g q) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ ↦
      neg_nonneg.mpr (hg q.1 q.2 (Finset.mem_filter.mp hq).2.1)
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, neg_le_neg_iff] at hle_neg
  have htoFinset : ∑ q ∈ (p.darts.map ordPair).toFinset, g q =
      (p.darts.map fun d ↦ g (min d.fst d.snd, max d.fst d.snd)).sum := by
    rw [List.sum_toFinset _ hnodup, List.map_map]
    rfl
  exact hdouble.trans_le (hle_neg.trans_eq htoFinset)

private def walkMax {G : SimpleGraph (Fin N)} {u₀ : Fin N} :
    ∀ {v : Fin N}, G.Walk v u₀ → Fin N
  | _, .nil => u₀
  | v, .cons _ q => max v (walkMax q)

private lemma start_le_walkMax {G : SimpleGraph (Fin N)} {u₀ v : Fin N} (q : G.Walk v u₀) :
    v ≤ walkMax q := by
  cases q with
  | nil => exact le_rfl
  | cons _ _ => exact le_max_left _ _

end GraphTransport

/-! ### Phase-sine subadditivity along symmetric connected graphs -/

section PhaseSineSubadditivity

variable {N : ℕ}

private lemma walk_sum_sin_sub_bound {G : SimpleGraph (Fin N)} {z : Fin N → ℝ} (hz : Monotone z)
    {u₀ u₁ : Fin N} (hlo : ∀ w : Fin N, u₀ ≤ w) (hhi : ∀ w : Fin N, w ≤ u₁)
    (hπ : z u₁ - z u₀ ≤ Real.pi) :
    ∀ {v : Fin N} (q : G.Walk v u₀),
      (z (walkMax q) - z u₀ ≤ Real.pi / 2 ∧
        (q.darts.map fun d ↦ Real.sin (z (min d.fst d.snd) - z (max d.fst d.snd))).sum ≤
          Real.sin (z u₀ - z (walkMax q))) ∨
      (q.darts.map fun d ↦ Real.sin (z (min d.fst d.snd) - z (max d.fst d.snd))).sum ≤
        Real.sin (z u₀ - z u₁)
  | _, .nil => Or.inl ⟨by simp [walkMax]; linarith [Real.pi_pos], by simp [walkMax]⟩
  | x, .cons (v := y) hadj q' => by
    have hterm_nonpos : Real.sin (z (min x y) - z (max x y)) ≤ 0 := by
      have hdiff_nn : 0 ≤ z (max x y) - z (min x y) := sub_nonneg.mpr (hz min_le_max)
      have hdiff_π : z (max x y) - z (min x y) ≤ Real.pi := by
        linarith [hz (hhi (max x y)), hz (hlo (min x y))]
      have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hdiff_nn hdiff_π
      rw [← neg_sub (z (max x y)), Real.sin_neg]
      linarith
    rcases walk_sum_sin_sub_bound hz hlo hhi hπ q' with ⟨hM, hS⟩ | hS
    · rcases le_total x (walkMax q') with hx | hx
      · left
        have hmax : walkMax (SimpleGraph.Walk.cons hadj q') = walkMax q' := max_eq_right hx
        refine ⟨by rw [hmax]; exact hM, ?_⟩
        simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, hmax]
        linarith
      · have hmax : walkMax (SimpleGraph.Walk.cons hadj q') = x := max_eq_left hx
        have hyM : y ≤ walkMax q' := start_le_walkMax q'
        have hyx : y ≤ x := hyM.trans hx
        have hsin_mono : Real.sin (z u₀ - z (walkMax q')) ≤ Real.sin (z u₀ - z y) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith)
            (by linarith [hz (hlo y), Real.pi_pos]) (by linarith [hz hyM])
        have hsin_step : Real.sin (z y - z x) + Real.sin (z u₀ - z y) ≤ Real.sin (z u₀ - z x) := by
          have h := sin_sub_add_sin_sub_le (a := z y - z x) (b := z u₀ - z y)
            (by linarith [hz (hhi x), hz (hlo y)]) (by linarith [hz hyx])
            (by linarith [hz hyM, Real.pi_pos]) (by linarith [hz (hlo y)])
          simpa [sub_add_sub_cancel] using h
        have hsum_x :
            ((SimpleGraph.Walk.cons hadj q').darts.map
              fun d ↦ Real.sin (z (min d.fst d.snd) - z (max d.fst d.snd))).sum ≤
              Real.sin (z u₀ - z x) := by
          simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons,
            min_eq_right hyx, max_eq_left hyx]
          linarith
        rcases le_or_gt (z x - z u₀) (Real.pi / 2) with hx_pi2 | hx_pi2
        · left
          rw [hmax]
          exact ⟨hx_pi2, hsum_x⟩
        · right
          have hsin_hi : Real.sin (z u₁ - z u₀) ≤ Real.sin (z x - z u₀) := by
            have h := Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [Real.pi_pos]) (by linarith)
              (show Real.pi - (z u₁ - z u₀) ≤ Real.pi - (z x - z u₀) by linarith [hz (hhi x)])
            rwa [Real.sin_pi_sub, Real.sin_pi_sub] at h
          have hneg : Real.sin (z u₀ - z x) ≤ Real.sin (z u₀ - z u₁) := by
            rw [← neg_sub (z x) (z u₀), Real.sin_neg, ← neg_sub (z u₁) (z u₀), Real.sin_neg]
            linarith
          exact hsum_x.trans hneg
    · right
      simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons]
      linarith

/-- Upper bound for the sum of $\sin(z_j - z_i)$ over directed positive-weight edges $(j, i)$ with
$j < i$ when $z$ is nondecreasing and `oscDiameter z < π`. -/
theorem sum_sin_sub_le_neg_sin_oscDiameter_of_lt_pi {Ψ : Matrix (Fin N) (Fin N) ℝ} {z : Fin N → ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) (hz : Monotone z) (hD : oscDiameter z < Real.pi) :
    ∑ i : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i ∧ (j, i) ∈ posEdgeSet Ψ),
        Real.sin (z j - z i) ≤ -Real.sin (oscDiameter z) := by
  have : NeZero N := hG.neZero
  let u₀ : Fin N := ⟨0, NeZero.pos N⟩
  let u₁ : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
  have hlo : ∀ w : Fin N, u₀ ≤ w := fun w ↦ Nat.zero_le w.val
  have hhi : ∀ w : Fin N, w ≤ u₁ := fun w ↦ by
    change w.val ≤ N - 1; have := w.isLt; omega
  have hdiam : oscDiameter z = z u₁ - z u₀ :=
    oscDiameter_eq_sub_of_monotone (σ := Equiv.refl (Fin N)) hz
  have hπ : z u₁ - z u₀ ≤ Real.pi := hdiam ▸ hD.le
  obtain ⟨q, hq⟩ := hG.connected.exists_isPath u₁ u₀
  have hnonpos : ∀ j i : Fin N, j < i → Real.sin (z j - z i) ≤ 0 := fun j i hji ↦ by
    have hnn : 0 ≤ z i - z j := sub_nonneg.mpr (hz hji.le)
    have hleπ : z i - z j ≤ Real.pi := (sub_le_oscDiameter z i j).trans hD.le
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hnn hleπ
    rw [← neg_sub (z i) (z j), Real.sin_neg]
    linarith
  have hwalk := double_sum_le_walk_sum hG (fun p ↦ Real.sin (z p.1 - z p.2)) hnonpos hq
  have hmax_eq : walkMax q = u₁ := le_antisymm (hhi _) (start_le_walkMax q)
  have hbound :
      (q.darts.map fun d ↦ Real.sin (z (min d.fst d.snd) - z (max d.fst d.snd))).sum ≤
        Real.sin (z u₀ - z u₁) := by
    rcases walk_sum_sin_sub_bound hz hlo hhi hπ q with ⟨_, hS⟩ | hS
    · rwa [hmax_eq] at hS
    · exact hS
  rw [hdiam, ← Real.sin_neg, neg_sub]
  exact hwalk.trans hbound

/-- Lower bound for the sum of $\sin(z_j - z_i)$ over directed positive-weight edges $(j, i)$ with
$i < j$ when $z$ is nondecreasing and `oscDiameter z < π`. -/
theorem sin_oscDiameter_le_sum_sin_sub_of_lt_pi {Ψ : Matrix (Fin N) (Fin N) ℝ} {z : Fin N → ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) (hz : Monotone z) (hD : oscDiameter z < Real.pi) :
    Real.sin (oscDiameter z) ≤
      ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j ∧ (j, i) ∈ posEdgeSet Ψ),
          Real.sin (z j - z i) := by
  rw [sum_gt_eq_neg_sum_lt hG.isSymm z Real.sin Real.sin_neg]
  linarith [sum_sin_sub_le_neg_sin_oscDiameter_of_lt_pi hG hz hD]

/-- Permutation-sorted upper bound for the sum of $\sin(z_{\sigma(j)} - z_{\sigma(i)})$ over pairs
$j < i$ with $(\sigma(j), \sigma(i)) \in \mathrm{posEdgeSet}(\Psi)$ when $z \circ \sigma$ is
nondecreasing and `oscDiameter z < π`. -/
theorem sum_sin_sub_perm_le_neg_sin_oscDiameter {Ψ : Matrix (Fin N) (Fin N) ℝ}
    {z : Fin N → ℝ} {σ : Equiv.Perm (Fin N)} (hG : IsSymmetricConnectedGraph Ψ)
    (hσ : Monotone (z ∘ σ)) (hD : oscDiameter z < Real.pi) :
    ∑ i : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i ∧ (σ j, σ i) ∈ posEdgeSet Ψ),
        Real.sin (z (σ j) - z (σ i)) ≤ -Real.sin (oscDiameter z) := by
  have hD' : oscDiameter (z ∘ σ) < Real.pi := (oscDiameter_comp_perm z σ).trans_lt hD
  have h := sum_sin_sub_le_neg_sin_oscDiameter_of_lt_pi
    (isSymmetricConnectedGraph_submatrix σ hG) hσ hD'
  rw [oscDiameter_comp_perm] at h
  simpa only [mem_posEdgeSet_submatrix_iff, Function.comp_apply] using h

/-- Permutation-sorted lower bound for the sum of $\sin(z_{\sigma(j)} - z_{\sigma(i)})$ over pairs
$i < j$ with $(\sigma(j), \sigma(i)) \in \mathrm{posEdgeSet}(\Psi)$ when $z \circ \sigma$ is
nondecreasing and `oscDiameter z < π`. -/
theorem sin_oscDiameter_le_sum_sin_sub_perm {Ψ : Matrix (Fin N) (Fin N) ℝ}
    {z : Fin N → ℝ} {σ : Equiv.Perm (Fin N)} (hG : IsSymmetricConnectedGraph Ψ)
    (hσ : Monotone (z ∘ σ)) (hD : oscDiameter z < Real.pi) :
    Real.sin (oscDiameter z) ≤
      ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j ∧ (σ j, σ i) ∈ posEdgeSet Ψ),
          Real.sin (z (σ j) - z (σ i)) := by
  have hD' : oscDiameter (z ∘ σ) < Real.pi := (oscDiameter_comp_perm z σ).trans_lt hD
  have h := sin_oscDiameter_le_sum_sin_sub_of_lt_pi
    (isSymmetricConnectedGraph_submatrix σ hG) hσ hD'
  rw [oscDiameter_comp_perm] at h
  simpa only [mem_posEdgeSet_submatrix_iff, Function.comp_apply] using h

/-- Two-sided phase-sine graph subadditivity at time $t$ when $\theta_1(t) \le \dots \le
\theta_N(t)$ and $D_\theta(t) < \gamma < \pi$. -/
theorem phase_sine_subadditivity {Ψ : Matrix (Fin N) (Fin N) ℝ} {θ : ℝ → Fin N → ℝ} {t γ : ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) (hmono : Monotone (θ t))
    (hD : oscDiameter (θ t) < γ) (hγ : γ < Real.pi) :
    (∑ i : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i ∧ (j, i) ∈ posEdgeSet Ψ),
        Real.sin (θ t j - θ t i) ≤ -Real.sin (oscDiameter (θ t))) ∧
    (Real.sin (oscDiameter (θ t)) ≤
      ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j ∧ (j, i) ∈ posEdgeSet Ψ),
          Real.sin (θ t j - θ t i)) :=
  ⟨sum_sin_sub_le_neg_sin_oscDiameter_of_lt_pi hG hmono (hD.trans hγ),
    sin_oscDiameter_le_sum_sin_sub_of_lt_pi hG hmono (hD.trans hγ)⟩

end PhaseSineSubadditivity

/-! ### Frequency-difference subadditivity along symmetric connected graphs -/

section FreqDiffSubadditivity

variable {N : ℕ}

private lemma walk_sum_sub_le {G : SimpleGraph (Fin N)} {z : Fin N → ℝ} (hz : Monotone z)
    {u₀ : Fin N} :
    ∀ {v : Fin N} (q : G.Walk v u₀),
      (q.darts.map fun d ↦ z (min d.fst d.snd) - z (max d.fst d.snd)).sum ≤
        z u₀ - z (walkMax q)
  | _, .nil => by simp [walkMax]
  | x, .cons (v := y) hadj q' => by
    have hS := walk_sum_sub_le hz q'
    rcases le_total x (walkMax q') with hx | hx
    · have hmax : walkMax (SimpleGraph.Walk.cons hadj q') = walkMax q' := max_eq_right hx
      have hterm : z (min x y) - z (max x y) ≤ 0 := sub_nonpos.mpr (hz min_le_max)
      simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, hmax]
      linarith
    · have hmax : walkMax (SimpleGraph.Walk.cons hadj q') = x := max_eq_left hx
      have hyM : y ≤ walkMax q' := start_le_walkMax q'
      have hyx : y ≤ x := hyM.trans hx
      simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons,
        min_eq_right hyx, max_eq_left hyx, hmax]
      linarith [hz hyM]

/-- Upper bound for the sum of $z_j - z_i$ over directed positive-weight edges $(j, i)$ with
$j < i$ when $z$ is nondecreasing. -/
theorem sum_sub_le_neg_oscDiameter {Ψ : Matrix (Fin N) (Fin N) ℝ} {z : Fin N → ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) (hz : Monotone z) :
    ∑ i : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i ∧ (j, i) ∈ posEdgeSet Ψ),
        (z j - z i) ≤ -oscDiameter z := by
  have : NeZero N := hG.neZero
  let u₀ : Fin N := ⟨0, NeZero.pos N⟩
  let u₁ : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
  have hdiam : oscDiameter z = z u₁ - z u₀ :=
    oscDiameter_eq_sub_of_monotone (σ := Equiv.refl (Fin N)) hz
  obtain ⟨q, hq⟩ := hG.connected.exists_isPath u₁ u₀
  have hnonpos : ∀ j i : Fin N, j < i → z j - z i ≤ 0 :=
    fun j i hji ↦ sub_nonpos.mpr (hz hji.le)
  have hwalk := double_sum_le_walk_sum hG (fun p ↦ z p.1 - z p.2) hnonpos hq
  have hS := walk_sum_sub_le hz q
  have hM : z u₁ ≤ z (walkMax q) := hz (start_le_walkMax q)
  linarith

/-- Lower bound for the sum of $z_j - z_i$ over directed positive-weight edges $(j, i)$ with
$i < j$ when $z$ is nondecreasing. -/
theorem oscDiameter_le_sum_sub {Ψ : Matrix (Fin N) (Fin N) ℝ} {z : Fin N → ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) (hz : Monotone z) :
    oscDiameter z ≤
      ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j ∧ (j, i) ∈ posEdgeSet Ψ),
          (z j - z i) := by
  rw [sum_gt_eq_neg_sum_lt hG.isSymm z (fun x ↦ x) (fun _ ↦ rfl)]
  linarith [sum_sub_le_neg_oscDiameter hG hz]

/-- Permutation-sorted upper bound for the sum of $z_{\sigma(j)} - z_{\sigma(i)}$ over pairs
$j < i$ with $(\sigma(j), \sigma(i)) \in \mathrm{posEdgeSet}(\Psi)$ when $z \circ \sigma$ is
nondecreasing. -/
theorem sum_sub_perm_le_neg_oscDiameter {Ψ : Matrix (Fin N) (Fin N) ℝ}
    {z : Fin N → ℝ} {σ : Equiv.Perm (Fin N)} (hG : IsSymmetricConnectedGraph Ψ)
    (hσ : Monotone (z ∘ σ)) :
    ∑ i : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i ∧ (σ j, σ i) ∈ posEdgeSet Ψ),
        (z (σ j) - z (σ i)) ≤ -oscDiameter z := by
  have h := sum_sub_le_neg_oscDiameter (isSymmetricConnectedGraph_submatrix σ hG) hσ
  rw [oscDiameter_comp_perm] at h
  simpa only [mem_posEdgeSet_submatrix_iff, Function.comp_apply] using h

/-- Permutation-sorted lower bound for the sum of $z_{\sigma(j)} - z_{\sigma(i)}$ over pairs
$i < j$ with $(\sigma(j), \sigma(i)) \in \mathrm{posEdgeSet}(\Psi)$ when $z \circ \sigma$ is
nondecreasing. -/
theorem oscDiameter_le_sum_sub_perm {Ψ : Matrix (Fin N) (Fin N) ℝ}
    {z : Fin N → ℝ} {σ : Equiv.Perm (Fin N)} (hG : IsSymmetricConnectedGraph Ψ)
    (hσ : Monotone (z ∘ σ)) :
    oscDiameter z ≤
      ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j ∧ (σ j, σ i) ∈ posEdgeSet Ψ),
          (z (σ j) - z (σ i)) := by
  have h := oscDiameter_le_sum_sub (isSymmetricConnectedGraph_submatrix σ hG) hσ
  rw [oscDiameter_comp_perm] at h
  simpa only [mem_posEdgeSet_submatrix_iff, Function.comp_apply] using h

/-- Two-sided frequency-difference graph subadditivity at time $t$ when
$\omega_1(t) \le \dots \le \omega_N(t)$. -/
theorem freq_diff_subadditivity {Ψ : Matrix (Fin N) (Fin N) ℝ} {ω : ℝ → Fin N → ℝ} {t : ℝ}
    (hG : IsSymmetricConnectedGraph Ψ) (hmono : Monotone (ω t)) :
    (∑ i : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i ∧ (j, i) ∈ posEdgeSet Ψ),
        (ω t j - ω t i) ≤ -oscDiameter (ω t)) ∧
    (oscDiameter (ω t) ≤
      ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j ∧ (j, i) ∈ posEdgeSet Ψ),
          (ω t j - ω t i)) :=
  ⟨sum_sub_le_neg_oscDiameter hG hmono, oscDiameter_le_sum_sub hG hmono⟩

end FreqDiffSubadditivity

end Papers.arxiv_2404_18488
