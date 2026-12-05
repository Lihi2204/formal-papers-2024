module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael. J Neely,
   "Multi-Player Resource-Sharing Games with Fair Reward Allocation", arXiv:2402.05300 (v4),
   https://arxiv.org/abs/2402.05300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05300.ThreePlayerSubproblems

import Mathlib.Data.Finset.Sort

/-!
# Explicit Solution of the Three-Player Singleton Game ($m = 3, r = 1$)

Formalization of the permutation dominance reduction and explicit optimal maximin strategy
(Theorem 2) for the three-player singleton game ($m = 3, r = 1$) in Section III-B
(`\label{subsec:solving_a0b0}`, `main.tex:506-604, 1124-1135`) of Mevan Wijewardena and
Michael J. Neely, *Multi-Player Resource-Sharing Games with Fair Reward Allocation*
(`arXiv:2402.05300v4`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_05300.seqVDenom_le_comp_equiv`,
  `Papers.arxiv_2402_05300.seqUDenom_le_comp_equiv`,
  `Papers.arxiv_2402_05300.seqV_comp_equiv_le`,
  `Papers.arxiv_2402_05300.seqU_comp_equiv_le`:
  permutation dominance inequalities showing that sorting rewards in non-increasing order maximizes
  every $V_a$ and $U_b$.
- `Papers.arxiv_2402_05300.worstCaseUtility_three_one_le_max`:
  global upper bound $f^{\mathrm{worst}}(\vec{p}) \le \max(U_u, V_v)$ over $\vec{p} \in \mathcal{I}$
  via reduction to subproblems (P2-1) and (P2-2).
- `Papers.arxiv_2402_05300.threePlayerSingletonOpt`,
  `Papers.arxiv_2402_05300.threePlayerSingletonOpt_mem_hypersimplex`,
  `Papers.arxiv_2402_05300.worstCaseUtility_threePlayerSingletonOpt`,
  `Papers.arxiv_2402_05300.isMaxOn_threePlayerSingletonOpt`,
  `Papers.arxiv_2402_05300.maximinUtility_three_one_eq`:
  explicit closed-form optimal maximin strategy $\vec{p}^* \in \mathcal{I}$ and optimal value
  $f^{\mathrm{maximin}} = \max(U_u, V_v)$ for $m = 3, r = 1$.
See `ThreePlayerBestResponse` for Lemma 6 and its witness.

## Source correspondence

- Subsection III-B (`\label{subsec:solving_a0b0}`, `main.tex:506-737`), Theorem 2, eqs.,:
  `seqV_comp_equiv_le`, `seqU_comp_equiv_le`, `worstCaseUtility_three_one_le_max`,
  `threePlayerSingletonOpt`, `isMaxOn_threePlayerSingletonOpt`, `maximinUtility_three_one_eq`.
- Subsection III-B, Lemma 6 (`\label{lemma:kind_of_nash}`, `main.tex:610-737`):
  `threePlayerMixedReward`, `isMinOn_assignPair_zero_one_threePlayerSingletonOpt`,
  `threePlayerMixedReward_player2_le`, `threePlayerMixedReward_player3_le`,
  `lemma6_threePlayerSingleton_bestResponse`.

## Source notes

None.
-/

public section

open Set

namespace Papers.arxiv_2402_05300

/-! ### Permutation Dominance and Reduction of the $n^2$ Linear Programs -/

private theorem sum_filter_le_comp_equiv_of_monotone {n : ℕ} {g : Fin n → ℝ} (hg : Monotone g)
    (σ : Fin n ≃ Fin n) (w : Fin n) :
    (∑ k : Fin n with k ≤ w, g k) ≤ ∑ k : Fin n with k ≤ w, g (σ k) := by
  let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k ≤ w)
  let T : Finset (Fin n) := S.map σ.toEmbedding
  have hT_sum : (∑ k ∈ T, g k) = ∑ k ∈ S, g (σ k) := Finset.sum_map S σ.toEmbedding g
  change (∑ k ∈ S, g k) ≤ ∑ k ∈ S, g (σ k)
  have hS : (∑ k ∈ S, g k) = (∑ k ∈ S \ T, g k) + ∑ k ∈ S ∩ T, g k := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have hT : (∑ k ∈ T, g k) = (∑ k ∈ T \ S, g k) + ∑ k ∈ S ∩ T, g k := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter T S),
      Finset.sdiff_union_inter]
  rw [← hT_sum, hS, hT]
  suffices h : (∑ x ∈ S \ T, g x) ≤ ∑ y ∈ T \ S, g y by linarith
  have hcard_eq : (S \ T).card = (T \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    have hST : T.card = S.card := Finset.card_map _
    rw [Finset.inter_comm T S] at h2; omega
  calc ∑ x ∈ S \ T, g x
      ≤ ∑ _x ∈ S \ T, g w := Finset.sum_le_sum fun x hx ↦
          hg (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
    _ = (S \ T).card • g w := Finset.sum_const (g w)
    _ = (T \ S).card • g w := by rw [hcard_eq]
    _ = ∑ _y ∈ T \ S, g w := (Finset.sum_const (g w)).symm
    _ ≤ ∑ y ∈ T \ S, g y := Finset.sum_le_sum fun y hy ↦ by
          have hynot : y ∉ S := (Finset.mem_sdiff.mp hy).2
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hynot
          exact hg hynot.le

/-- Any permutation of a positive antitone reward vector $E$ increases or preserves the leading
harmonic sum `seqVDenom`. -/
theorem seqVDenom_le_comp_equiv {n : ℕ} {E : Fin n → ℝ} (hE : ∀ k, 0 < E k) (hanti : Antitone E)
    (σ : Fin n ≃ Fin n) (w : Fin n) :
    seqVDenom E w ≤ seqVDenom (E ∘ σ) w := by
  rw [seqVDenom_def, seqVDenom_def]
  have hmono : Monotone (fun k : Fin n ↦ 1 / E k) := fun j k hjk ↦
    one_div_le_one_div_of_le (hE k) (hanti hjk)
  exact sum_filter_le_comp_equiv_of_monotone hmono σ w

/-- Any permutation of a positive antitone reward vector $E$ increases or preserves the weighted
leading harmonic sum `seqUDenom`. -/
theorem seqUDenom_le_comp_equiv {n : ℕ} {E : Fin n → ℝ} (hE : ∀ k, 0 < E k) (hanti : Antitone E)
    (σ : Fin n ≃ Fin n) (w : Fin n) :
    seqUDenom E w ≤ seqUDenom (E ∘ σ) w := by
  rw [seqUDenom_eq_add_seqVDenom w.pos, seqUDenom_eq_add_seqVDenom w.pos]
  have h0 : E (σ ⟨0, w.pos⟩) ≤ E ⟨0, w.pos⟩ := hanti (Fin.le_def.mpr (Nat.zero_le _))
  have h2 : 2 / E ⟨0, w.pos⟩ ≤ 2 / E (σ ⟨0, w.pos⟩) :=
    div_le_div_of_nonneg_left zero_le_two (hE _) h0
  exact add_le_add h2 (seqVDenom_le_comp_equiv hE hanti σ w)

/-- Permutation dominance for $V_a$: any permutation $D = E \circ \sigma$ of a positive antitone
reward vector $E$ satisfies $V_a(D) \le V_a(E)$. -/
theorem seqV_comp_equiv_le {n : ℕ} {E : Fin n → ℝ} (hE : ∀ k, 0 < E k) (hanti : Antitone E)
    (σ : Fin n ≃ Fin n) (a : Fin n) :
    seqV (E ∘ σ) a ≤ seqV E a := by
  rw [seqV_def, seqV_def]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg a.1) (seqVDenom_pos hE a)
    (seqVDenom_le_comp_equiv hE hanti σ a)

/-- Permutation dominance for $U_b$: any permutation $D = E \circ \sigma$ of a positive antitone
reward vector $E$ satisfies $U_b(D) \le U_b(E)$. -/
theorem seqU_comp_equiv_le {n : ℕ} {E : Fin n → ℝ} (hE : ∀ k, 0 < E k) (hanti : Antitone E)
    (σ : Fin n ≃ Fin n) (b : Fin n) :
    seqU (E ∘ σ) b ≤ seqU E b := by
  rw [seqU_def, seqU_def]
  exact div_le_div_of_nonneg_left (by positivity) (seqUDenom_pos hE b)
    (seqUDenom_le_comp_equiv hE hanti σ b)

private theorem exists_perm_one {n : ℕ} (hn : 0 < n) (a : Fin n) :
    ∃ σ : Fin n ≃ Fin n, σ ⟨0, hn⟩ = a ∧
      ∀ j k : Fin n, 1 ≤ j.1 → j ≤ k → σ j ≤ σ k := by
  let s : Finset (Fin n) := Finset.univ.erase a
  have hcard : s.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  let e : Fin (n - 1) ≃o s := s.orderIsoOfFin hcard
  let f : Fin n → Fin n := fun k ↦
    if hk : k.1 = 0 then a else (e ⟨k.1 - 1, by omega⟩).1
  have hf_inj : Function.Injective f := by
    intro j k hjk
    dsimp [f] at hjk
    split_ifs at hjk with hj0 hk0 hk0
    · exact Fin.ext (hj0.trans hk0.symm)
    · exfalso
      have hmem : (e ⟨k.1 - 1, by omega⟩).1 ∈ s := (e ⟨k.1 - 1, by omega⟩).2
      rw [← hjk] at hmem; exact (Finset.mem_erase.mp hmem).1 rfl
    · exfalso
      have hmem : (e ⟨j.1 - 1, by omega⟩).1 ∈ s := (e ⟨j.1 - 1, by omega⟩).2
      rw [hjk] at hmem; exact (Finset.mem_erase.mp hmem).1 rfl
    · have heq : e ⟨j.1 - 1, by omega⟩ = e ⟨k.1 - 1, by omega⟩ := Subtype.ext hjk
      have hval := congrArg Fin.val (e.injective heq)
      dsimp at hval; exact Fin.ext (by omega)
  let σ : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, by simp [σ, f], fun j k hj1 hjk ↦ ?_⟩
  have hj0 : j.1 ≠ 0 := by omega
  have hk0 : k.1 ≠ 0 := by omega
  change f j ≤ f k
  simp only [f, hj0, hk0, ↓reduceDIte]
  exact e.monotone (Fin.le_def.mpr (Nat.sub_le_sub_right (Fin.le_def.mp hjk) 1))

private theorem exists_perm_two {n : ℕ} (hn : 2 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    ∃ σ : Fin n ≃ Fin n, σ ⟨0, by omega⟩ = a ∧ σ ⟨1, hn⟩ = b ∧
      ∀ j k : Fin n, 2 ≤ j.1 → j ≤ k → σ j ≤ σ k := by
  let s : Finset (Fin n) := (Finset.univ.erase a).erase b
  have hcard : s.card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega
  let e : Fin (n - 2) ≃o s := s.orderIsoOfFin hcard
  let f : Fin n → Fin n := fun k ↦
    if hk0 : k.1 = 0 then a else if hk1 : k.1 = 1 then b else (e ⟨k.1 - 2, by omega⟩).1
  have hf_inj : Function.Injective f := by
    intro j k hjk
    dsimp [f] at hjk
    split_ifs at hjk with hj0 hk0 hk1 hj1 hk0 hk1 hk0 hk1
    · exact Fin.ext (hj0.trans hk0.symm)
    · exact False.elim (hab hjk)
    · exfalso
      have hmem := (e ⟨k.1 - 2, by omega⟩).2
      rw [← hjk] at hmem; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1 rfl
    · exact False.elim (hab hjk.symm)
    · exact Fin.ext (hj1.trans hk1.symm)
    · exfalso
      have hmem := (e ⟨k.1 - 2, by omega⟩).2
      rw [← hjk] at hmem; exact (Finset.mem_erase.mp hmem).1 rfl
    · exfalso
      have hmem := (e ⟨j.1 - 2, by omega⟩).2
      rw [hjk] at hmem; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1 rfl
    · exfalso
      have hmem := (e ⟨j.1 - 2, by omega⟩).2
      rw [hjk] at hmem; exact (Finset.mem_erase.mp hmem).1 rfl
    · have heq : e ⟨j.1 - 2, by omega⟩ = e ⟨k.1 - 2, by omega⟩ := Subtype.ext hjk
      have hval := congrArg Fin.val (e.injective heq)
      dsimp at hval; exact Fin.ext (by omega)
  let σ : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, by simp [σ, f], by simp [σ, f], fun j k hj2 hjk ↦ ?_⟩
  have hj0 : j.1 ≠ 0 := by omega
  have hj1 : j.1 ≠ 1 := by omega
  have hk0 : k.1 ≠ 0 := by omega
  have hk1 : k.1 ≠ 1 := by omega
  change f j ≤ f k
  simp only [f, hj0, hj1, hk0, hk1, ↓reduceDIte]
  exact e.monotone (Fin.le_def.mpr (Nat.sub_le_sub_right (Fin.le_def.mp hjk) 2))

private def permEuclidean {n : ℕ} (σ : Fin n ≃ Fin n)
    (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k ↦ p (σ k)

@[simp] private theorem permEuclidean_apply {n : ℕ} (σ : Fin n ≃ Fin n)
    (p : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    permEuclidean σ p k = p (σ k) := rfl

private theorem permEuclidean_mem_hypersimplex {n : ℕ} (σ : Fin n ≃ Fin n)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ hypersimplex n 1) :
    permEuclidean σ p ∈ hypersimplex n 1 := by
  rw [mem_hypersimplex_iff] at hp ⊢
  refine ⟨fun k ↦ hp.1 (σ k), ?_⟩
  simp only [permEuclidean_apply, Equiv.sum_comp σ, hp.2]

/-- Global upper bound for the three-player singleton game: for any positive antitone reward vector
$E$ and any $\vec{p} \in \mathcal{I}$, $f^{\mathrm{worst}}(\vec{p}) \le \max(U_u, V_v)$. -/
theorem worstCaseUtility_three_one_le_max {n : ℕ} (hn : 2 ≤ n) {E : Fin n → ℝ}
    (hE : ∀ k, 0 < E k) (hanti : Antitone E)
    {u v : Fin n} (hu : ∀ j : Fin n, seqU E j ≤ seqU E u)
    (hv : ∀ j : Fin n, 1 ≤ j.1 → seqV E j ≤ seqV E v)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ hypersimplex n 1) :
    worstCaseUtility 3 1 E p ≤ max (seqU E u) (seqV E v) := by
  obtain ⟨a, b, hab, ha, hb⟩ := exists_top_two_indices hn E p
  by_cases hgt : 3 * (E b * p b) < E a * p a
  · obtain ⟨σ, hσ0, hσ_mono⟩ := exists_perm_one (by omega) a
    let F : Fin n → ℝ := E ∘ σ
    let q : EuclideanSpace ℝ (Fin n) := permEuclidean σ p
    have hF_pos : ∀ k, 0 < F k := fun k ↦ hE (σ k)
    have hF_anti : ∀ j k : Fin n, 1 ≤ j.1 → j ≤ k → F k ≤ F j :=
      fun j k hj1 hjk ↦ hanti (hσ_mono j k hj1 hjk)
    have hq_feas : q ∈ p21FeasibleSet (by omega) F := by
      rw [mem_p21FeasibleSet_iff]
      refine ⟨permEuclidean_mem_hypersimplex σ hp, fun k hk1 ↦ ?_⟩
      have hne : σ k ≠ a := by
        rw [← hσ0]; exact fun h ↦ (by omega : k.1 ≠ 0) (congrArg Fin.val (σ.injective h))
      have hle_b : E (σ k) * p (σ k) ≤ E b * p b := hb (σ k) hne
      simp only [q, F, Function.comp_apply, permEuclidean_apply, hσ0]
      linarith
    have hobj_eq : worstCaseUtility 3 1 E p = f1Obj (by omega) F q := by
      rw [(worstCaseUtility_three_one_of_gt E p hab ha hb hgt.le).2.2, f1Obj_def]
      simp only [q, F, Function.comp_apply, permEuclidean_apply, hσ0]
      have hsum : (∑ k : Fin n, p (σ k) * E (σ k)) = ∑ k : Fin n, E k * p k :=
        (Equiv.sum_comp σ (fun k ↦ p k * E k)).trans
          (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)
      rw [hsum]; ring
    let uF := argmaxU (by omega) F
    have hmax := isMaxOn_p21Opt (by omega) hF_pos hF_anti (seqU_le_argmaxU (by omega) F) hq_feas
    rw [hobj_eq]
    calc f1Obj (by omega) F q
        ≤ f1Obj (by omega) F (p21Opt F uF) := hmax
      _ = seqU F uF := f1Obj_p21Opt (by omega) hF_pos uF
      _ ≤ seqU E uF := seqU_comp_equiv_le hE hanti σ uF
      _ ≤ seqU E u := hu uF
      _ ≤ max (seqU E u) (seqV E v) := le_max_left _ _
  · have hle : E a * p a ≤ 3 * (E b * p b) := not_lt.mp hgt
    obtain ⟨σ, hσ0, hσ1, hσ_mono⟩ := exists_perm_two hn hab
    let F : Fin n → ℝ := E ∘ σ
    let q : EuclideanSpace ℝ (Fin n) := permEuclidean σ p
    have hF_pos : ∀ k, 0 < F k := fun k ↦ hE (σ k)
    have hF_anti : ∀ j k : Fin n, 2 ≤ j.1 → j ≤ k → F k ≤ F j :=
      fun j k hj2 hjk ↦ hanti (hσ_mono j k hj2 hjk)
    have hq_feas : q ∈ p22FeasibleSet hn F := by
      rw [mem_p22FeasibleSet_iff]
      refine ⟨permEuclidean_mem_hypersimplex σ hp, ?_, ?_, fun k hk2 ↦ ?_⟩
      · simp only [q, F, Function.comp_apply, permEuclidean_apply, hσ0, hσ1]; linarith
      · simp only [q, F, Function.comp_apply, permEuclidean_apply, hσ0, hσ1]; linarith [ha b]
      · have hne : σ k ≠ a := by
          rw [← hσ0]; exact fun h ↦ (by omega : k.1 ≠ 0) (congrArg Fin.val (σ.injective h))
        have hle_b : E (σ k) * p (σ k) ≤ E b * p b := hb (σ k) hne
        simp only [q, F, Function.comp_apply, permEuclidean_apply, hσ1]
        linarith
    have hobj_eq : worstCaseUtility 3 1 E p = f2Obj hn F q := by
      rw [(worstCaseUtility_three_one_of_le E p hab ha hb hle).2.2, f2Obj_def]
      simp only [q, F, Function.comp_apply, permEuclidean_apply, hσ0, hσ1]
      have hsum : (∑ k : Fin n, p (σ k) * E (σ k)) = ∑ k : Fin n, E k * p k :=
        (Equiv.sum_comp σ (fun k ↦ p k * E k)).trans
          (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)
      rw [hsum]; ring
    let uF := argmaxUFromTwo hn F
    let vF := argmaxV hn F
    have huF1 : 1 ≤ uF.1 := one_le_argmaxUFromTwo hn F
    have hvF1 : 1 ≤ vF.1 := one_le_argmaxV hn F
    rw [hobj_eq]
    by_cases hcase : seqU F uF ≤ seqV F vF
    · have hVU : seqU F vF ≤ seqV F vF := (seqU_le_argmaxUFromTwo hn F hvF1).trans hcase
      have hmax := isMaxOn_p22OptCase1 hn hF_pos hF_anti hvF1
        (fun j hj ↦ seqV_le_argmaxV hn F hj) hVU hq_feas
      calc f2Obj hn F q
          ≤ f2Obj hn F (p22OptCase1 F vF) := hmax
        _ = seqV F vF := f2Obj_p22OptCase1 hn hF_pos hvF1
        _ ≤ seqV E vF := seqV_comp_equiv_le hE hanti σ vF
        _ ≤ seqV E v := hv vF hvF1
        _ ≤ max (seqU E u) (seqV E v) := le_max_right _ _
    · have hUV : seqV F uF ≤ seqU F uF :=
        (seqV_le_argmaxV hn F huF1).trans (not_le.mp hcase).le
      have hmax := isMaxOn_p22OptCase2 hn hF_pos hF_anti huF1
        (fun j hj ↦ seqU_le_argmaxUFromTwo hn F hj) hUV hq_feas
      calc f2Obj hn F q
          ≤ f2Obj hn F (p22OptCase2 F uF) := hmax
        _ = seqU F uF := f2Obj_p22OptCase2 hn hF_pos huF1
        _ ≤ seqU E uF := seqU_comp_equiv_le hE hanti σ uF
        _ ≤ seqU E u := hu uF
        _ ≤ max (seqU E u) (seqV E v) := le_max_left _ _

/-! ### Explicit Optimal Maximin Strategy and Value for $m = 3, r = 1$ -/

/-- Worst-case expected utility of `p22OptCase1 E v` equals $V_v$ for any $v$ with $1 \le v.1$. -/
theorem worstCaseUtility_p22OptCase1 {n : ℕ} (hn : 2 ≤ n) {E : Fin n → ℝ} (hE : ∀ k, 0 < E k)
    {v : Fin n} (hv1 : 1 ≤ v.1) :
    worstCaseUtility 3 1 E (p22OptCase1 E v) = seqV E v := by
  have hD_pos : 0 < seqVDenom E v := seqVDenom_pos hE v
  have h0v : (⟨0, by omega⟩ : Fin n) ≤ v := Fin.le_def.mpr (Nat.zero_le _)
  have h1v : (⟨1, hn⟩ : Fin n) ≤ v := Fin.le_def.mpr hv1
  have hprod : ∀ k : Fin n, E k * p22OptCase1 E v k =
      if k ≤ v then 1 / seqVDenom E v else 0 := fun k ↦ by
    have hEk_ne : E k ≠ 0 := (hE k).ne'
    simp only [p22OptCase1_apply]
    by_cases hkv : k ≤ v
    · simp only [hkv, ↓reduceIte]; field_simp
    · simp [hkv]
  have hab : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, hn⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have ha : ∀ k : Fin n,
      E k * p22OptCase1 E v k ≤ E ⟨0, by omega⟩ * p22OptCase1 E v ⟨0, by omega⟩ := fun k ↦ by
    rw [hprod k, hprod ⟨0, by omega⟩]; simp only [h0v, ↓reduceIte]
    split_ifs
    · exact le_rfl
    · positivity
  have hb : ∀ k : Fin n, k ≠ ⟨0, by omega⟩ →
      E k * p22OptCase1 E v k ≤ E ⟨1, hn⟩ * p22OptCase1 E v ⟨1, hn⟩ := fun k _ ↦ by
    rw [hprod k, hprod ⟨1, hn⟩]; simp only [h1v, ↓reduceIte]
    split_ifs
    · exact le_rfl
    · positivity
  have hle : E ⟨0, by omega⟩ * p22OptCase1 E v ⟨0, by omega⟩ ≤
      3 * (E ⟨1, hn⟩ * p22OptCase1 E v ⟨1, hn⟩) := by
    rw [hprod ⟨0, by omega⟩, hprod ⟨1, hn⟩]; simp only [h0v, h1v, ↓reduceIte]
    linarith [one_div_pos.mpr hD_pos]
  rw [(worstCaseUtility_three_one_of_le E (p22OptCase1 E v) hab ha hb hle).2.2]
  have h_eq : (∑ k : Fin n, E k * p22OptCase1 E v k) -
      (1 / 2 : ℝ) * (E ⟨0, by omega⟩ * p22OptCase1 E v ⟨0, by omega⟩) -
      (1 / 2 : ℝ) * (E ⟨1, hn⟩ * p22OptCase1 E v ⟨1, hn⟩) =
      f2Obj hn E (p22OptCase1 E v) := by
    rw [f2Obj_def]
    have hsum : (∑ k : Fin n, E k * p22OptCase1 E v k) =
        ∑ k : Fin n, p22OptCase1 E v k * E k :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hsum]; ring
  rw [h_eq, f2Obj_p22OptCase1 hn hE hv1]

/-- Worst-case expected utility of `p21Opt E u` equals $U_u$ for any $u \in \mathrm{Fin}(n)$. -/
theorem worstCaseUtility_p21Opt {n : ℕ} (hn : 2 ≤ n) {E : Fin n → ℝ} (hE : ∀ k, 0 < E k)
    (u : Fin n) :
    worstCaseUtility 3 1 E (p21Opt E u) = seqU E u := by
  have hD_pos : 0 < seqUDenom E u := seqUDenom_pos hE u
  have h0u : (⟨0, by omega⟩ : Fin n) ≤ u := Fin.le_def.mpr (Nat.zero_le _)
  have hprod : ∀ k : Fin n, E k * p21Opt E u k =
      if k ≤ u then (if k.1 = 0 then (3 : ℝ) else 1) / seqUDenom E u else 0 := fun k ↦ by
    have hEk_ne : E k ≠ 0 := (hE k).ne'
    simp only [p21Opt_apply]
    by_cases hku : k ≤ u
    · simp only [hku, ↓reduceIte]; field_simp
    · simp [hku]
  have hab : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, hn⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have ha : ∀ k : Fin n,
      E k * p21Opt E u k ≤ E ⟨0, by omega⟩ * p21Opt E u ⟨0, by omega⟩ := fun k ↦ by
    rw [hprod k, hprod ⟨0, by omega⟩]; simp only [h0u, ↓reduceIte]
    split_ifs
    · exact le_rfl
    · exact div_le_div_of_nonneg_right (by norm_num) hD_pos.le
    · positivity
  have hb : ∀ k : Fin n, k ≠ ⟨0, by omega⟩ →
      E k * p21Opt E u k ≤ E ⟨1, hn⟩ * p21Opt E u ⟨1, hn⟩ := fun k hk0 ↦ by
    have hk_ne0 : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
    rw [hprod k, hprod ⟨1, hn⟩]
    simp only [hk_ne0, one_ne_zero, ↓reduceIte]
    by_cases h1u : (⟨1, hn⟩ : Fin n) ≤ u
    · simp only [h1u, ↓reduceIte]
      split_ifs
      · exact le_rfl
      · positivity
    · have hku : ¬ (k ≤ u) := fun h ↦
        h1u (Fin.le_def.mpr (Nat.le_trans (Nat.pos_of_ne_zero hk_ne0) (Fin.le_def.mp h)))
      simp [h1u, hku]
  have hle : 3 * (E ⟨1, hn⟩ * p21Opt E u ⟨1, hn⟩) ≤
      E ⟨0, by omega⟩ * p21Opt E u ⟨0, by omega⟩ := by
    rw [hprod ⟨1, hn⟩, hprod ⟨0, by omega⟩]
    simp only [h0u, one_ne_zero, ↓reduceIte]
    split_ifs
    · exact le_of_eq (by ring)
    · rw [mul_zero]; positivity
  rw [(worstCaseUtility_three_one_of_gt E (p21Opt E u) hab ha hb hle).2.2]
  have h_eq : (∑ k : Fin n, E k * p21Opt E u k) -
      (2 / 3 : ℝ) * (E ⟨0, by omega⟩ * p21Opt E u ⟨0, by omega⟩) =
      f1Obj (by omega) E (p21Opt E u) := by
    rw [f1Obj_def]
    have hsum : (∑ k : Fin n, E k * p21Opt E u k) =
        ∑ k : Fin n, p21Opt E u k * E k :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hsum]; ring
  rw [h_eq, f1Obj_p21Opt (by omega) hE u]

/-- Explicit optimal strategy $\vec{p}^*$ for the three-player singleton game ($m = 3, r = 1$),
equal to `p22OptCase1 E v` when $V_v > U_u$ and `p21Opt E u` when $U_u \ge V_v$, where
$u = \arg\max_{1 \le i \le n} U_i$ and $v = \arg\max_{2 \le i \le n} V_i$. -/
noncomputable def threePlayerSingletonOpt {n : ℕ} (hn : 2 ≤ n)
    (E : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  let u := argmaxU (by omega) E
  let v := argmaxV hn E
  if seqU E u < seqV E v then p22OptCase1 E v else p21Opt E u

theorem threePlayerSingletonOpt_def {n : ℕ} (hn : 2 ≤ n) (E : Fin n → ℝ) :
    threePlayerSingletonOpt hn E =
      if seqU E (argmaxU (by omega) E) < seqV E (argmaxV hn E) then
        p22OptCase1 E (argmaxV hn E)
      else
        p21Opt E (argmaxU (by omega) E) := by rfl

/-- Membership of `threePlayerSingletonOpt hn E` in the simplex $\mathcal{I}$. -/
theorem threePlayerSingletonOpt_mem_hypersimplex {n : ℕ} (hn : 2 ≤ n) {E : Fin n → ℝ}
    (hE : ∀ k, 0 < E k) :
    threePlayerSingletonOpt hn E ∈ hypersimplex n 1 := by
  rw [threePlayerSingletonOpt_def]
  split_ifs
  · exact p22OptCase1_mem_hypersimplex hE _
  · exact p21Opt_mem_hypersimplex hE _

/-- The worst-case expected utility of `threePlayerSingletonOpt hn E` equals $\max(U_u, V_v)$. -/
theorem worstCaseUtility_threePlayerSingletonOpt {n : ℕ} (hn : 2 ≤ n) {E : Fin n → ℝ}
    (hE : ∀ k, 0 < E k) :
    worstCaseUtility 3 1 E (threePlayerSingletonOpt hn E) =
      max (seqU E (argmaxU (by omega) E)) (seqV E (argmaxV hn E)) := by
  rw [threePlayerSingletonOpt_def]
  split_ifs with hlt
  · rw [worstCaseUtility_p22OptCase1 hn hE (one_le_argmaxV hn E), max_eq_right hlt.le]
  · rw [worstCaseUtility_p21Opt hn hE, max_eq_left (not_lt.mp hlt)]

/-- Under positive non-increasing resource rewards $E_1 \ge E_2 \ge \dots \ge E_n > 0$,
`threePlayerSingletonOpt hn E` maximizes $f^{\mathrm{worst}}(\vec{p})$ over
$\vec{p} \in \mathcal{I}$. -/
theorem isMaxOn_threePlayerSingletonOpt {n : ℕ} (hn : 2 ≤ n) {E : Fin n → ℝ}
    (hE : ∀ k, 0 < E k) (hanti : Antitone E) :
    IsMaxOn (worstCaseUtility 3 1 E) (hypersimplex n 1) (threePlayerSingletonOpt hn E) := by
  intro p hp
  rw [worstCaseUtility_threePlayerSingletonOpt hn hE]
  exact worstCaseUtility_three_one_le_max hn hE hanti (seqU_le_argmaxU (by omega) E)
    (fun j hj ↦ seqV_le_argmaxV hn E hj) hp

/-- Under positive non-increasing resource rewards $E_1 \ge \dots \ge E_n > 0$, the optimal
maximin utility for $m = 3, r = 1$ equals $\max(U_u, V_v)$. -/
theorem maximinUtility_three_one_eq {n : ℕ} (hn : 2 ≤ n) {E : Fin n → ℝ}
    (hE : ∀ k, 0 < E k) (hanti : Antitone E) :
    maximinUtility 3 1 E =
      max (seqU E (argmaxU (by omega) E)) (seqV E (argmaxV hn E)) := by
  have hpStar : threePlayerSingletonOpt hn E ∈ hypersimplex n ((1 : ℕ) : ℝ) := by
    simpa using threePlayerSingletonOpt_mem_hypersimplex hn hE
  have hmax := isMaxOn_threePlayerSingletonOpt hn hE hanti
  rw [← worstCaseUtility_threePlayerSingletonOpt hn hE]
  refine le_antisymm ?_ (worstCaseUtility_le_maximinUtility E hpStar)
  rw [maximinUtility_def]
  refine csSup_le ((hypersimplex_nonempty (by omega) (by omega)).image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact hmax (by simpa using hp)

/-! ### Concrete Intended-Domain Sanity Witnesses ($n = 3, m = 3, r = 1$) -/

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

/-- Concrete intended-domain verification of the $V_v > U_u$ regime on $n = 3$ resources with
strictly decreasing positive rewards $E = (5, 4, 3)$, where $U_u = 180 / 71 < 120 / 47 = V_v$ and
$f^{\mathrm{maximin}} = 120 / 47$. -/
theorem threePlayer_singleton_case1_witness :
    let E : Fin 3 → ℝ := ![5, 4, 3]
    (∀ k, 0 < E k) ∧ Antitone E ∧
    seqU E 2 = 180 / 71 ∧ seqV E 2 = 120 / 47 ∧
    seqU E (argmaxU (by decide) E) < seqV E (argmaxV (by decide) E) ∧
    maximinUtility 3 1 E = 120 / 47 := by
  dsimp only
  set E : Fin 3 → ℝ := ![5, 4, 3]
  have hE : ∀ k : Fin 3, 0 < E k := fun k ↦ by
    rcases fin3_cases k with rfl | rfl | rfl <;> norm_num [E]
  have hanti : Antitone E := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> simp [E] at hjk ⊢ <;> norm_num
  have hU0 : seqU E 0 = 5 / 3 := by
    rw [seqU_def, seqUDenom_def, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [E, Fin.le_def]
  have hU1 : seqU E 1 = 40 / 17 := by
    rw [seqU_def, seqUDenom_def, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [E, Fin.le_def]
  have hU2 : seqU E 2 = 180 / 71 := by
    rw [seqU_def, seqUDenom_def, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [E, Fin.le_def]
  have hV1 : seqV E 1 = 20 / 9 := by
    rw [seqV_def, seqVDenom_def, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [E, Fin.le_def]
  have hV2 : seqV E 2 = 120 / 47 := by
    rw [seqV_def, seqVDenom_def, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [E, Fin.le_def]
  have hmaxU : seqU E (argmaxU (by decide) E) = 180 / 71 := by
    refine le_antisymm ?_ (hU2 ▸ seqU_le_argmaxU (by decide) E 2)
    rcases fin3_cases (argmaxU (by decide) E) with h | h | h <;> rw [h] <;> linarith
  have hmaxV : seqV E (argmaxV (by decide) E) = 120 / 47 := by
    refine le_antisymm ?_ (hV2 ▸ seqV_le_argmaxV (by decide) E (j := 2) (by decide))
    have hv1 := one_le_argmaxV (by decide) E
    rcases fin3_cases (argmaxV (by decide) E) with h | h | h <;> rw [h] at hv1 ⊢
    · norm_num at hv1
    · linarith
    · linarith
  refine ⟨hE, hanti, hU2, hV2, by linarith, ?_⟩
  rw [maximinUtility_three_one_eq (by decide) hE hanti, hmaxU, hmaxV]
  norm_num

/-- Concrete intended-domain verification of the $U_u \ge V_v$ regime on $n = 3$ resources with
strictly decreasing positive rewards $E = (6, 3, 2)$, where $V_v = 2 < 12 / 5 = U_u$ and
$f^{\mathrm{maximin}} = 12 / 5$. -/
theorem threePlayer_singleton_case2_witness :
    let E : Fin 3 → ℝ := ![6, 3, 2]
    (∀ k, 0 < E k) ∧ Antitone E ∧
    seqU E 1 = 12 / 5 ∧ seqV E 1 = 2 ∧
    seqV E (argmaxV (by decide) E) ≤ seqU E (argmaxU (by decide) E) ∧
    maximinUtility 3 1 E = 12 / 5 := by
  dsimp only
  set E : Fin 3 → ℝ := ![6, 3, 2]
  have hE : ∀ k : Fin 3, 0 < E k := fun k ↦ by
    rcases fin3_cases k with rfl | rfl | rfl <;> norm_num [E]
  have hanti : Antitone E := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> simp [E] at hjk ⊢ <;> norm_num
  have hU0 : seqU E 0 = 2 := by
    rw [seqU_def, seqUDenom_def, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [E, Fin.le_def]
  have hU1 : seqU E 1 = 12 / 5 := by
    rw [seqU_def, seqUDenom_def, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [E, Fin.le_def]
  have hU2 : seqU E 2 = 9 / 4 := by
    rw [seqU_def, seqUDenom_def, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [E, Fin.le_def]
  have hV1 : seqV E 1 = 2 := by
    rw [seqV_def, seqVDenom_def, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [E, Fin.le_def]
  have hV2 : seqV E 2 = 2 := by
    rw [seqV_def, seqVDenom_def, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [E, Fin.le_def]
  have hmaxU : seqU E (argmaxU (by decide) E) = 12 / 5 := by
    refine le_antisymm ?_ (hU1 ▸ seqU_le_argmaxU (by decide) E 1)
    rcases fin3_cases (argmaxU (by decide) E) with h | h | h <;> rw [h] <;> linarith
  have hmaxV : seqV E (argmaxV (by decide) E) = 2 := by
    refine le_antisymm ?_ (hV1 ▸ seqV_le_argmaxV (by decide) E (j := 1) (by decide))
    have hv1 := one_le_argmaxV (by decide) E
    rcases fin3_cases (argmaxV (by decide) E) with h | h | h <;> rw [h] at hv1 ⊢
    · norm_num at hv1
    · linarith
    · linarith
  refine ⟨hE, hanti, hU1, hV1, by linarith, ?_⟩
  rw [maximinUtility_three_one_eq (by decide) hE hanti, hmaxU, hmaxV]
  norm_num

end Papers.arxiv_2402_05300

end
