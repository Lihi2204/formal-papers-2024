module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannik Irmai, Lucas Fabian Naumann, Bjoern
   Andres, "Chorded cycle facets of the clique partitioning polytope", arXiv:2411.03407 (v1),
   https://arxiv.org/abs/2411.03407. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03407.CycleEquality

/-!
# Necessity of the Facet Conditions for Chorded Cycle Inequalities

Proof of the necessity direction of Theorem `thm:main-theorem`: if the $q$-chorded $k$-cycle
inequality ($2 \le q \le k / 2$) induces a facet of $\mathrm{CP}_k$, then:

1. `mod_eq_one_of_inducesFacet`: $k \equiv 1 \pmod q$ (Condition `(i)`).
2. `three_mul_add_one_cond_of_inducesFacet`: if $k = 3q + 1$, then $q = 3$ or $q$ is even
   (Condition `(ii)`).

## Source correspondence

- `sections/chorded-cycles.tex` (`arXiv:2411.03407v1`, Section 4,
  lines 91–150): necessity proof of Theorem `thm:main-theorem`.
-/

@[expose] public section

open Finset Set

namespace Papers.arxiv_2411_03407

/-! ### 1. Necessity of $k \equiv 1 \pmod q$ -/

section NecessityModOne

private lemma not_indiscrete_of_qChordedCycle_eq {k q : ℕ} [NeZero k] (hq2 : 2 ≤ q)
    (hqk : 2 * q ≤ k) {P : Finpartition (Finset.univ : Finset (Fin k))}
    (hP : qChordedCycleVec k q hq2 hqk ⬝ᵥ partitionVec P = qChordedCycleRHS k q) :
    P ≠ Finpartition.indiscrete Finset.univ_nonempty.ne_empty := by
  intro htop
  subst htop
  rw [indiscrete_dotProduct_eq_zero] at hP
  have hbounds := ceil_div_bounds hq2 hqk
  have hrhs : (Nat.ceil ((k : ℝ) / (q : ℝ)) : ℝ) < (k : ℝ) := by exact_mod_cast hbounds.2.2.2
  rw [qChordedCycleRHS_def] at hP
  linarith

private lemma mod_eq_one_of_condB {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    {P : Finpartition (Finset.univ : Finset (Fin k))}
    (hB : CycleEqCondB k q hq2 hqk P) : k % q = 1 := by
  let _ : NeZero k := ⟨by omega⟩
  let hk : 2 ≤ k := by omega
  let Pcyc := inducedCyclePartition hk P
  obtain ⟨_, U, hU, hUcard, hU'card⟩ := hB
  have hsum := Pcyc.sum_card_parts
  rw [Finset.card_univ, ZMod.card, ← Finset.add_sum_erase Pcyc.parts (fun W ↦ W.card) hU,
    hUcard] at hsum
  have hcon : ∑ W ∈ Pcyc.parts.erase U, W.card = ∑ _ ∈ Pcyc.parts.erase U, q :=
    Finset.sum_congr rfl fun W hW ↦
      hU'card W (Finset.mem_of_mem_erase hW) (Finset.ne_of_mem_erase hW)
  rw [hcon, Finset.sum_const, Finset.card_erase_of_mem hU, smul_eq_mul] at hsum
  have hk_eq : k = (Pcyc.parts.card - 1) * q + (q + 1) := by linarith
  rw [hk_eq]
  have h1 : ((Pcyc.parts.card - 1) * q + (q + 1)) % q = (q + 1) % q :=
    Nat.mul_add_mod' (Pcyc.parts.card - 1) q (q + 1)
  have h2 : (q + 1) % q = 1 % q := Nat.add_mod_left q 1
  rw [h1, h2, Nat.mod_eq_of_lt (by omega)]

/-- Necessity of Condition `(i)` of Theorem `thm:main-theorem`: if the $q$-chorded $k$-cycle
inequality induces a facet of $\mathrm{CP}_k$, then $k \equiv 1 \pmod q$. -/
theorem mod_eq_one_of_inducesFacet {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (hf : InducesFacet (qChordedCycleVec k q hq2 hqk) (qChordedCycleRHS k q)) :
    k % q = 1 := by
  by_contra hmod
  let _ : NeZero k := ⟨by omega⟩
  let hk : 2 ≤ k := by omega
  let hq0 : (q : ZMod k) ≠ 0 := q_ne_zero_zmod hq2 hqk
  let a := qChordedCycleVec k q hq2 hqk
  let α := qChordedCycleRHS k q
  let b : CompleteEdge k → ℝ := ∑ i : ZMod k, Pi.single (cycleEdge hk i) (1 : ℝ)
  refine not_inducesFacet_of_partition_equation (a := a) (b := b) (α := α) (β := α)
    (qChordedCycle_valid k q hq2 hqk) (fun P hP ↦ ?_) ?_ hf
  · have hPne : P ≠ Finpartition.indiscrete Finset.univ_nonempty.ne_empty :=
      not_indiscrete_of_qChordedCycle_eq hq2 hqk hP
    rcases (qChordedCycle_eq_iff hq2 hqk P).mp hP with hA | hB
    · obtain ⟨hcard, _, _⟩ := hA
      have hb_dot : b ⬝ᵥ partitionVec P =
          ∑ i : ZMod k, partitionVec P (cycleEdge hk i) := by
        simp only [b, dotProduct, Finset.sum_apply, Pi.single_apply, Finset.sum_mul,
          ite_mul, one_mul, zero_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hb_dot, sum_partitionVec_cycleEdge_eq_sub_card_parts hk hPne, hcard]
      rfl
    · exact False.elim (hmod (mod_eq_one_of_condB hq2 hqk hB))
  · rintro ⟨c, hbc⟩
    have h1 : b (cycleEdge hk 0) = 1 := by
      simp only [b, Finset.sum_apply, Pi.single_apply]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi
        simp [(cycleEdge_injective_of_three_le (by omega : 3 ≤ k)).ne hi |>.symm]
      · intro h0
        exact absurd (Finset.mem_univ 0) h0
    have hq : b (chordEdge hk 0 (q : ZMod k) hq0) = 0 := by
      simp only [b, Finset.sum_apply, Pi.single_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [(cycleEdge_ne_qChord hq2 hqk hk hq0 i 0).symm]
    have h1' := congrFun hbc (cycleEdge hk 0)
    have hq' := congrFun hbc (chordEdge hk 0 (q : ZMod k) hq0)
    simp only [a, Pi.smul_apply, smul_eq_mul, qChordedCycleVec_cycleEdge, mul_one,
      qChordedCycleVec_qChord] at h1' hq'
    rw [h1] at h1'
    rw [hq, ← h1', one_mul] at hq'
    split_ifs at hq' <;> norm_num at hq'

end NecessityModOne

/-! ### 2. Necessity of $(q = 3 \lor \mathrm{Even}\ q)$ when $k = 3q + 1$ -/

section NecessityThreeMulAddOne

private lemma ceil_three_mul_add_one {k q : ℕ} (hq2 : 2 ≤ q) (hk3 : k = 3 * q + 1) :
    Nat.ceil ((k : ℝ) / (q : ℝ)) = 4 := by
  rw [Nat.ceil_eq_iff (by omega : 4 ≠ 0)]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hq_pos]
    have h41 : (4 - 1 : ℕ) = 3 := rfl
    rw [h41]
    exact_mod_cast (by omega : 3 * q < k)
  · rw [div_le_iff₀ hq_pos]
    have h4 : ((4 : ℕ) : ℝ) * (q : ℝ) = ((4 * q : ℕ) : ℝ) := by push_cast; ring
    rw [h4]
    exact_mod_cast (by omega : k ≤ 4 * q)

private lemma cyclicInterval_eq_of_pred_disjoint {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {P : Finpartition (Finset.univ : Finset (Fin k))}
    (hP : P ≠ Finpartition.indiscrete Finset.univ_nonempty.ne_empty)
    {Q U : Finset (ZMod k)} (hQ : Q ∈ (inducedCyclePartition hk P).parts)
    (hdisj : Disjoint Q U) {x p : ZMod k} (hxQ : x ∈ Q) (hpU : p ∈ U) (hpx : p + 1 = x) :
    Q = (Finset.range Q.card).image (fun r : ℕ ↦ x + (r : ZMod k)) := by
  obtain ⟨b, hb, _, _⟩ := inducedCyclePartition_part_eq_cyclicInterval hk hP hQ
  have hx_img := hb ▸ hxQ
  rw [Finset.mem_image] at hx_img
  obtain ⟨r, hr, hbr⟩ := hx_img
  rw [Finset.mem_range] at hr
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hbx : b = x := by simpa using hbr
    rwa [hbx] at hb
  · exfalso
    have hmemQ : b + ((r - 1 : ℕ) : ZMod k) ∈ Q := by
      rw [hb]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    have heq : b + ((r - 1 : ℕ) : ZMod k) = p := by
      apply add_right_cancel (b := (1 : ZMod k))
      calc b + ((r - 1 : ℕ) : ZMod k) + 1
          = b + ((r - 1 + 1 : ℕ) : ZMod k) := by push_cast; ring
        _ = b + (r : ZMod k) := by rw [Nat.sub_add_cancel hr_pos]
        _ = x := hbr
        _ = p + 1 := hpx.symm
    exact Finset.disjoint_left.mp hdisj hmemQ (heq ▸ hpU)

private lemma not_mem_cyclicInterval_of_lt {k : ℕ} (a : ZMod k)
    {s n : ℕ} (hs : s ≤ n) (hn : n < k) :
    a + (n : ZMod k) ∉ (Finset.range s).image (fun r : ℕ ↦ a + (r : ZMod k)) := by
  rw [Finset.mem_image]
  rintro ⟨r, hr, heq⟩
  rw [Finset.mem_range] at hr
  have hinj := injOn_add_natCast_range (le_refl k) a
    (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr hn) heq
  omega

private lemma eq_of_card_parts_three_of_subset {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {P : Finpartition (Finset.univ : Finset (Fin k))}
    (hP : P ≠ Finpartition.indiscrete Finset.univ_nonempty.ne_empty)
    (hcard3 : (inducedCyclePartition hk P).parts.card = 3)
    {V : Finset (Fin k)} (hV : V ∈ P.parts)
    {U₁ U₂ : Finset (ZMod k)} (hU₁ : U₁ ∈ (inducedCyclePartition hk P).parts)
    (hU₂ : U₂ ∈ (inducedCyclePartition hk P).parts)
    (hsub₁ : U₁ ⊆ V.image (zmodFin hk).symm)
    (hsub₂ : U₂ ⊆ V.image (zmodFin hk).symm) :
    U₁ = U₂ := by
  by_contra hne
  let Pcyc := inducedCyclePartition hk P
  obtain ⟨a₁, ha₁, hs₁_pos, hs₁_lt⟩ := inducedCyclePartition_part_eq_cyclicInterval hk hP hU₁
  let s₁ := U₁.card
  let x₁ : ZMod k := a₁ + (s₁ : ZMod k)
  have hx₁_not : x₁ ∉ U₁ := ha₁ ▸ not_mem_cyclicInterval_of_lt a₁ le_rfl hs₁_lt
  let W₁ := Pcyc.part x₁
  have hW₁ : W₁ ∈ Pcyc.parts := Pcyc.part_mem.mpr (Finset.mem_univ x₁)
  have hx₁_mem : x₁ ∈ W₁ := Pcyc.mem_part (Finset.mem_univ x₁)
  have hW₁_ne_U₁ : W₁ ≠ U₁ := fun h ↦ hx₁_not (h ▸ hx₁_mem)
  have hp₁_mem : a₁ + ((s₁ - 1 : ℕ) : ZMod k) ∈ U₁ := by
    rw [ha₁]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  have hp₁_adj : a₁ + ((s₁ - 1 : ℕ) : ZMod k) + 1 = x₁ := by
    dsimp [x₁]
    have hs1 : s₁ - 1 + 1 = s₁ := Nat.sub_add_cancel hs₁_pos
    calc a₁ + ((s₁ - 1 : ℕ) : ZMod k) + 1
        = a₁ + ((s₁ - 1 + 1 : ℕ) : ZMod k) := by push_cast; ring
      _ = a₁ + (s₁ : ZMod k) := by rw [hs1]
  have hW₁_not_sub : ¬ (W₁ ⊆ V.image (zmodFin hk).symm) := fun hsubW ↦
    inducedCyclePartition_not_adj_of_ne_of_subset hk P hV hU₁ hW₁ hW₁_ne_U₁.symm
      hsub₁ hsubW hp₁_mem (hp₁_adj ▸ hx₁_mem)
  have hW₁_ne_U₂ : W₁ ≠ U₂ := fun h ↦ hW₁_not_sub (h ▸ hsub₂)
  have hparts_eq : Pcyc.parts = {U₁, U₂, W₁} := by
    refine (Finset.eq_of_subset_of_card_le (fun U hU ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl | rfl <;> assumption
    · rw [hcard3, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [hW₁_ne_U₂.symm]
      · simp [hne, hW₁_ne_U₁.symm]
  have hW₁_eq := cyclicInterval_eq_of_pred_disjoint hk hP hW₁
    (Pcyc.disjoint hW₁ hU₁ hW₁_ne_U₁) hx₁_mem hp₁_mem hp₁_adj
  let w₁ := W₁.card
  obtain ⟨_, _, hw₁_pos, _⟩ := inducedCyclePartition_part_eq_cyclicInterval hk hP hW₁
  obtain ⟨_, _, hs₂_pos, _⟩ := inducedCyclePartition_part_eq_cyclicInterval hk hP hU₂
  have hsum_eq : s₁ + w₁ + U₂.card = k := by
    have hs := Pcyc.sum_card_parts
    rw [Finset.card_univ, ZMod.card, hparts_eq, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_singleton] at hs
    · change s₁ + (U₂.card + w₁) = k at hs; omega
    · simp [hW₁_ne_U₂.symm]
    · simp [hne, hW₁_ne_U₁.symm]
  have hsw_lt : s₁ + w₁ < k := by omega
  let x₂ : ZMod k := a₁ + ((s₁ + w₁ : ℕ) : ZMod k)
  have hx₂_not_U₁ : x₂ ∉ U₁ := ha₁ ▸ not_mem_cyclicInterval_of_lt a₁ (by omega) hsw_lt
  have hx₂_not_W₁ : x₂ ∉ W₁ := by
    rw [hW₁_eq]
    have hx₂' : x₂ = x₁ + (w₁ : ZMod k) := by dsimp [x₁, x₂]; push_cast; ring
    rw [hx₂']
    exact not_mem_cyclicInterval_of_lt x₁ le_rfl (by omega)
  have hx₂_in_U₂ : x₂ ∈ U₂ := by
    have hx₂_part : Pcyc.part x₂ ∈ Pcyc.parts := Pcyc.part_mem.mpr (Finset.mem_univ x₂)
    rw [hparts_eq] at hx₂_part
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₂_part
    rcases hx₂_part with h | h | h
    · exact False.elim (hx₂_not_U₁ (h ▸ Pcyc.mem_part (Finset.mem_univ x₂)))
    · exact h ▸ Pcyc.mem_part (Finset.mem_univ x₂)
    · exact False.elim (hx₂_not_W₁ (h ▸ Pcyc.mem_part (Finset.mem_univ x₂)))
  have hp₂_mem : x₁ + ((w₁ - 1 : ℕ) : ZMod k) ∈ W₁ := by
    rw [hW₁_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  have hp₂_adj : x₁ + ((w₁ - 1 : ℕ) : ZMod k) + 1 = x₂ := by
    dsimp [x₁, x₂]
    calc a₁ + (s₁ : ZMod k) + ((w₁ - 1 : ℕ) : ZMod k) + 1
        = a₁ + ((s₁ + (w₁ - 1 + 1) : ℕ) : ZMod k) := by push_cast; ring
      _ = a₁ + ((s₁ + w₁ : ℕ) : ZMod k) := by rw [Nat.sub_add_cancel hw₁_pos]
  have hU₂_eq := cyclicInterval_eq_of_pred_disjoint hk hP hU₂
    (Pcyc.disjoint hU₂ hW₁ hW₁_ne_U₂.symm) hx₂_in_U₂ hp₂_mem hp₂_adj
  let s₂ := U₂.card
  have hadj21 := inducedCyclePartition_not_adj_of_ne_of_subset hk P hV hU₂ hU₁
    (Ne.symm hne) hsub₂ hsub₁ (x := x₂ + ((s₂ - 1 : ℕ) : ZMod k))
    (by rw [hU₂_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
  have ha₁_mem : a₁ ∈ U₁ := by
    rw [ha₁]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hs₁_pos, by simp⟩
  have hx₂_last : x₂ + ((s₂ - 1 : ℕ) : ZMod k) + 1 = a₁ := by
    calc x₂ + ((s₂ - 1 : ℕ) : ZMod k) + 1
        = a₁ + ((s₁ + w₁ + (s₂ - 1 + 1) : ℕ) : ZMod k) := by
          dsimp [x₂]; push_cast; ring
      _ = a₁ + (k : ZMod k) := by
          have hkw : s₁ + w₁ + (s₂ - 1 + 1) = k := by omega
          rw [hkw]
      _ = a₁ := by rw [ZMod.natCast_self, add_zero]
  exact hadj21 (hx₂_last ▸ ha₁_mem)

private lemma not_condB_of_inSamePart_add_q_add_two {k q : ℕ} (hq2 : 2 ≤ q) (hk3 : k = 3 * q + 1)
    {P : Finpartition (Finset.univ : Finset (Fin k))}
    (hB : CycleEqCondB k q hq2 (by omega) P) (i₀ : ZMod k) :
    ¬ inSamePart P (zmodFin (by omega) i₀)
        (zmodFin (by omega) (i₀ + ((q + 2 : ℕ) : ZMod k))) := by
  intro hsame
  let _ : NeZero k := ⟨by omega⟩
  let hk : 2 ≤ k := by omega
  let Pcyc := inducedCyclePartition hk P
  have hPne : P ≠ Finpartition.indiscrete Finset.univ_nonempty.ne_empty :=
    not_indiscrete_of_qChordedCycle_eq hq2 (by omega)
      ((qChordedCycle_eq_iff hq2 (by omega) P).mpr (Or.inr hB))
  obtain ⟨V, hV, hi₀V, hi₂V⟩ := hsame
  have hsub₁ := part_subset_of_mem_part hk hV hi₀V
  have hsub₂ := part_subset_of_mem_part hk hV hi₂V
  obtain ⟨hcardB, U₀, hU₀, hU₀_card, hU'_card⟩ := hB
  rw [ceil_three_mul_add_one hq2 hk3] at hcardB
  have hpart_eq : Pcyc.part i₀ = Pcyc.part (i₀ + ((q + 2 : ℕ) : ZMod k)) :=
    eq_of_card_parts_three_of_subset hk hPne hcardB hV
      (Pcyc.part_mem.mpr (Finset.mem_univ _)) (Pcyc.part_mem.mpr (Finset.mem_univ _)) hsub₁ hsub₂
  let U := Pcyc.part i₀
  have hU_mem : U ∈ Pcyc.parts := Pcyc.part_mem.mpr (Finset.mem_univ i₀)
  have hU_le : U.card ≤ q + 1 := by
    by_cases hU0 : U = U₀
    · rw [hU0, hU₀_card]
    · rw [hU'_card U hU_mem hU0]; omega
  obtain ⟨a, ha, _, _⟩ := inducedCyclePartition_part_eq_cyclicInterval hk hPne hU_mem
  have h1 : i₀ ∈ U := Pcyc.mem_part (Finset.mem_univ i₀)
  have h2 : i₀ + ((q + 2 : ℕ) : ZMod k) ∈ U := by
    dsimp only [U]; rw [hpart_eq]; exact Pcyc.mem_part (Finset.mem_univ _)
  rw [ha, Finset.mem_image] at h1 h2
  obtain ⟨r₁, hr₁, hr₁_eq⟩ := h1
  obtain ⟨r₂, hr₂, hr₂_eq⟩ := h2
  rw [Finset.mem_range] at hr₁ hr₂
  have hdiff : ((q + 2 : ℕ) : ZMod k) = (r₂ : ZMod k) - (r₁ : ZMod k) := by
    calc ((q + 2 : ℕ) : ZMod k) = (i₀ + ((q + 2 : ℕ) : ZMod k)) - i₀ := by ring
      _ = (a + (r₂ : ZMod k)) - (a + (r₁ : ZMod k)) := by rw [← hr₂_eq, ← hr₁_eq]
      _ = (r₂ : ZMod k) - (r₁ : ZMod k) := by ring
  rcases le_or_gt r₁ r₂ with hle | hgt
  · have hsub_eq : ((q + 2 : ℕ) : ZMod k) = ((r₂ - r₁ : ℕ) : ZMod k) := by
      rw [Nat.cast_sub hle, hdiff]
    have hval := congrArg ZMod.val hsub_eq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    omega
  · have hzero : ((q + 2 + (r₁ - r₂) : ℕ) : ZMod k) = 0 := by
      rw [Nat.cast_add, Nat.cast_sub hgt.le, hdiff]
      ring
    exact natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega) hzero

private lemma zmod_add_val_add_val_sub {k : ℕ} [NeZero k] {x y : ZMod k} (hxy : x ≠ y) :
    (y - x).val + (x - y).val = k := by
  have hnz : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hneg : x - y = -(y - x) := by ring
  rw [hneg, ZMod.neg_val]
  simp only [hnz, ↓reduceIte]
  have hlt := ZMod.val_lt (y - x)
  omega

private lemma zmod_val_sub_of_not_mem_interval {k : ℕ} [NeZero k] (a y : ZMod k) (s : ℕ)
    (hy : ∀ r < s, y ≠ a + (r : ZMod k)) :
    s ≤ (y - a).val := by
  by_contra hlt
  push Not at hlt
  have heq : y = a + ((y - a).val : ZMod k) := by
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  exact hy (y - a).val hlt heq

private lemma cyclicInterval_subset_Ioo' {k : ℕ} {U : Finset (ZMod k)} {a j : ZMod k}
    (haU : U = (Finset.range U.card).image (fun r : ℕ ↦ a + (r : ZMod k)))
    {u m v : ℕ} (hum : u < m) (hmv : m < v)
    (hmU : j + (m : ZMod k) ∈ U) (huU : j + (u : ZMod k) ∉ U)
    (hvU : j + (v : ZMod k) ∉ U) :
    U ⊆ (Finset.Ioo u v).image (fun t : ℕ ↦ j + (t : ZMod k)) := by
  rw [haU] at hmU huU hvU ⊢
  obtain ⟨rm, hrm, harm⟩ := Finset.mem_image.mp hmU; rw [Finset.mem_range] at hrm
  intro x hx; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_range] at hr; rw [Finset.mem_image]
  rcases le_or_gt r rm with hle | hgt
  · have hlt_mu : rm - r < m - u := by
      by_contra hge; push Not at hge; apply huU
      refine Finset.mem_image.mpr ⟨rm - (m - u), Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; linear_combination harm
    refine ⟨m - (rm - r), Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [Nat.cast_sub (by omega), Nat.cast_sub hle]; linear_combination -harm
  · have hlt_vm : r - rm < v - m := by
      by_contra hge; push Not at hge; apply hvU
      refine Finset.mem_image.mpr ⟨rm + (v - m), Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.cast_add, Nat.cast_sub (by omega)]; linear_combination harm
    refine ⟨m + (r - rm), Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; linear_combination -harm

private lemma disjoint_shifted_range {k : ℕ} (a : ZMod k)
    {o₁ n₁ o₂ n₂ : ℕ} (ho : o₁ + n₁ ≤ o₂) (hk : o₂ + n₂ ≤ k) :
    Disjoint ((Finset.range n₁).image fun t : ℕ ↦ a + ((o₁ + t : ℕ) : ZMod k))
      ((Finset.range n₂).image fun t : ℕ ↦ a + ((o₂ + t : ℕ) : ZMod k)) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [Finset.mem_image] at hx₁ hx₂
  obtain ⟨t₁, ht₁, rfl⟩ := hx₁
  obtain ⟨t₂, ht₂, heq⟩ := hx₂
  rw [Finset.mem_range] at ht₁ ht₂
  have hinj := injOn_add_natCast_range (le_refl k) a
    (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) heq
  omega

private lemma condA_four_block_structure {k q : ℕ} (hq2 : 2 ≤ q) (hk3 : k = 3 * q + 1)
    {P : Finpartition (Finset.univ : Finset (Fin k))}
    (hA : CycleEqCondA k q hq2 (by omega) P) (i₀ : ZMod k)
    (hsame : inSamePart P (zmodFin (by omega) i₀)
      (zmodFin (by omega) (i₀ + ((q + 2 : ℕ) : ZMod k)))) :
    ∃ (a₁ : ZMod k) (s₁ : ℕ), 1 ≤ s₁ ∧ s₁ ≤ q ∧
      ∀ j : ZMod k,
        inSamePart P (zmodFin (by omega) j)
          (zmodFin (by omega) (j + ((q + 2 : ℕ) : ZMod k))) ↔
        (((j - a₁).val < s₁ ∧
            s₁ + q ≤ (j + ((q + 2 : ℕ) : ZMod k) - a₁).val ∧
            (j + ((q + 2 : ℕ) : ZMod k) - a₁).val ≤ 2 * q) ∨
          (s₁ + q ≤ (j - a₁).val ∧ (j - a₁).val ≤ 2 * q ∧
            (j + ((q + 2 : ℕ) : ZMod k) - a₁).val < s₁)) := by
  let _ : NeZero k := ⟨by omega⟩
  let hk : 2 ≤ k := by omega
  let Pcyc := inducedCyclePartition hk P
  have hPne : P ≠ Finpartition.indiscrete Finset.univ_nonempty.ne_empty :=
    not_indiscrete_of_qChordedCycle_eq hq2 (by omega)
      ((qChordedCycle_eq_iff hq2 (by omega) P).mpr (Or.inl hA))
  obtain ⟨hcardA, hUle, ha3⟩ := hA
  rw [ceil_three_mul_add_one hq2 hk3] at hcardA
  obtain ⟨V, hV, hi₀V, hi₂V⟩ := hsame
  let U₁ := Pcyc.part i₀
  let U₂ := Pcyc.part (i₀ + ((q + 2 : ℕ) : ZMod k))
  have hU₁ : U₁ ∈ Pcyc.parts := Pcyc.part_mem.mpr (Finset.mem_univ _)
  have hU₂ : U₂ ∈ Pcyc.parts := Pcyc.part_mem.mpr (Finset.mem_univ _)
  have hsub₁ := part_subset_of_mem_part hk hV hi₀V
  have hsub₂ := part_subset_of_mem_part hk hV hi₂V
  obtain ⟨a₁, ha₁, hs₁_pos, _⟩ := inducedCyclePartition_part_eq_cyclicInterval hk hPne hU₁
  obtain ⟨a₂, ha₂, hs₂_pos, _⟩ := inducedCyclePartition_part_eq_cyclicInterval hk hPne hU₂
  let s₁ := U₁.card
  let s₂ := U₂.card
  have hs₁_le : s₁ ≤ q := hUle U₁ hU₁
  have hs₂_le : s₂ ≤ q := hUle U₂ hU₂
  have hU₁₂_ne : U₁ ≠ U₂ := by
    intro heq
    have h1 : i₀ ∈ U₁ := Pcyc.mem_part (Finset.mem_univ _)
    have h2 : i₀ + ((q + 2 : ℕ) : ZMod k) ∈ U₁ := heq ▸ Pcyc.mem_part (Finset.mem_univ _)
    rw [ha₁, Finset.mem_image] at h1 h2
    obtain ⟨r₁, hr₁, hr₁_eq⟩ := h1
    obtain ⟨r₂, hr₂, hr₂_eq⟩ := h2
    rw [Finset.mem_range] at hr₁ hr₂
    have hdiff : ((q + 2 : ℕ) : ZMod k) = (r₂ : ZMod k) - (r₁ : ZMod k) := by
      calc ((q + 2 : ℕ) : ZMod k) = (i₀ + ((q + 2 : ℕ) : ZMod k)) - i₀ := by ring
        _ = (a₁ + (r₂ : ZMod k)) - (a₁ + (r₁ : ZMod k)) := by rw [← hr₂_eq, ← hr₁_eq]
        _ = (r₂ : ZMod k) - (r₁ : ZMod k) := by ring
    rcases le_or_gt r₁ r₂ with hle | hgt
    · have hsub_eq : ((q + 2 : ℕ) : ZMod k) = ((r₂ - r₁ : ℕ) : ZMod k) := by
        rw [Nat.cast_sub hle, hdiff]
      have hval := congrArg ZMod.val hsub_eq
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      omega
    · have hzero : ((q + 2 + (r₁ - r₂) : ℕ) : ZMod k) = 0 := by
        rw [Nat.cast_add, Nat.cast_sub hgt.le, hdiff]
        ring
      exact natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega) hzero
  have ha₁_mem : a₁ ∈ U₁ := by
    rw [ha₁]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hs₁_pos, by simp⟩
  have ha₂_mem : a₂ ∈ U₂ := by
    rw [ha₂]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hs₂_pos, by simp⟩
  have ha₁₂_ne : a₁ ≠ a₂ := fun h ↦
    Finset.disjoint_left.mp (Pcyc.disjoint hU₁ hU₂ hU₁₂_ne) ha₁_mem (h ▸ ha₂_mem)
  have ha₂_not : ∀ r < s₁, a₂ ≠ a₁ + (r : ZMod k) := fun r hr h ↦
    Finset.disjoint_left.mp (Pcyc.disjoint hU₁ hU₂ hU₁₂_ne)
      (by rw [ha₁]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hr)) (h ▸ ha₂_mem)
  have ha₁_not : ∀ r < s₂, a₁ ≠ a₂ + (r : ZMod k) := fun r hr h ↦
    Finset.disjoint_left.mp (Pcyc.disjoint hU₁ hU₂ hU₁₂_ne)
      ha₁_mem (h ▸ by rw [ha₂]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hr))
  have hs₁_le_val : s₁ ≤ (a₂ - a₁).val :=
    zmod_val_sub_of_not_mem_interval a₁ a₂ s₁ ha₂_not
  have hs₂_le_val : s₂ ≤ (a₁ - a₂).val :=
    zmod_val_sub_of_not_mem_interval a₂ a₁ s₂ ha₁_not
  let d₁ := (a₂ - a₁).val - s₁
  let d₂ := (a₁ - a₂).val - s₂
  have hsum_val := zmod_add_val_add_val_sub ha₁₂_ne
  have hsum_k : s₁ + d₁ + s₂ + d₂ = k := by omega
  have ha₂_eq : a₁ + ((s₁ + d₁ : ℕ) : ZMod k) = a₂ := by
    have hsd : s₁ + d₁ = (a₂ - a₁).val := by omega
    rw [hsd, ZMod.natCast_zmod_val, add_sub_cancel]
  have ha₁_eq : a₂ + ((s₂ + d₂ : ℕ) : ZMod k) = a₁ := by
    have hsd : s₂ + d₂ = (a₁ - a₂).val := by omega
    rw [hsd, ZMod.natCast_zmod_val, add_sub_cancel]
  have hd₁_ge : q ≤ d₁ := by
    have hgt := ha3 V hV U₂ hU₂ U₁ hU₁ hU₁₂_ne.symm hsub₂ hsub₁
      a₂ ha₂_mem (a₁ + ((s₁ - 1 : ℕ) : ZMod k))
      (by rw [ha₁]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
    have hsub_d : a₂ - (a₁ + ((s₁ - 1 : ℕ) : ZMod k)) = ((d₁ + 1 : ℕ) : ZMod k) := by
      rw [← ha₂_eq]
      have hsd : s₁ + d₁ = (s₁ - 1) + (d₁ + 1) := by omega
      rw [hsd]
      push_cast
      ring
    rw [hsub_d, ZMod.val_natCast_of_lt (by omega)] at hgt
    omega
  have hd₂_ge : q ≤ d₂ := by
    have hgt := ha3 V hV U₁ hU₁ U₂ hU₂ hU₁₂_ne hsub₁ hsub₂
      a₁ ha₁_mem (a₂ + ((s₂ - 1 : ℕ) : ZMod k))
      (by rw [ha₂]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
    have hsub_d : a₁ - (a₂ + ((s₂ - 1 : ℕ) : ZMod k)) = ((d₂ + 1 : ℕ) : ZMod k) := by
      rw [← ha₁_eq]
      have hsd : s₂ + d₂ = (s₂ - 1) + (d₂ + 1) := by omega
      rw [hsd]
      push_cast
      ring
    rw [hsub_d, ZMod.val_natCast_of_lt (by omega)] at hgt
    omega
  let A₁₀ : Finset (ZMod k) :=
    (Finset.range d₁).image fun t : ℕ ↦ a₁ + ((s₁ + t : ℕ) : ZMod k)
  let A₂₀ : Finset (ZMod k) :=
    (Finset.range d₂).image fun t : ℕ ↦ a₁ + ((s₁ + d₁ + s₂ + t : ℕ) : ZMod k)
  have hU₁_eq' : U₁ = (Finset.range s₁).image fun t : ℕ ↦ a₁ + ((0 + t : ℕ) : ZMod k) := by
    simpa only [zero_add] using ha₁
  have hU₂_pre : U₂ = (Finset.range s₂).image fun t : ℕ ↦ a₁ + ((s₁ + d₁ + t : ℕ) : ZMod k) := by
    rw [ha₂, ← ha₂_eq]
    ext y
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨t, ht, hy⟩ ↦ ⟨t, ht, by subst hy; push_cast; ring⟩,
      fun ⟨t, ht, hy⟩ ↦ ⟨t, ht, by subst hy; push_cast; ring⟩⟩
  have hdisj_U₁A₁₀ : Disjoint U₁ A₁₀ := by
    rw [hU₁_eq']; exact disjoint_shifted_range a₁ (by omega) (by omega)
  have hdisj_A₁₀U₂ : Disjoint A₁₀ U₂ := by
    rw [hU₂_pre]; exact disjoint_shifted_range a₁ (by omega) (by omega)
  have hdisj_U₂A₂₀ : Disjoint U₂ A₂₀ := by
    rw [hU₂_pre]; exact disjoint_shifted_range a₁ (by omega) (by omega)
  have hdisj_U₁A₂₀ : Disjoint U₁ A₂₀ := by
    rw [hU₁_eq']; exact disjoint_shifted_range a₁ (by omega) (by omega)
  have hdisj_A₁₀₂₀ : Disjoint A₁₀ A₂₀ :=
    disjoint_shifted_range a₁ (by omega) (by omega)
  let x₁ : ZMod k := a₁ + (s₁ : ZMod k)
  let x₂ : ZMod k := a₁ + ((s₁ + d₁ + s₂ : ℕ) : ZMod k)
  have hx₁_A₁₀ : x₁ ∈ A₁₀ :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp [x₁]⟩
  have hx₂_A₂₀ : x₂ ∈ A₂₀ :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp [x₂]⟩
  let Q₁ := Pcyc.part x₁
  let Q₂ := Pcyc.part x₂
  have hQ₁_mem : Q₁ ∈ Pcyc.parts := Pcyc.part_mem.mpr (Finset.mem_univ x₁)
  have hQ₂_mem : Q₂ ∈ Pcyc.parts := Pcyc.part_mem.mpr (Finset.mem_univ x₂)
  have hx₁_Q₁ : x₁ ∈ Q₁ := Pcyc.mem_part (Finset.mem_univ x₁)
  have hx₂_Q₂ : x₂ ∈ Q₂ := Pcyc.mem_part (Finset.mem_univ x₂)
  have hQ₁_ne_U₁ : Q₁ ≠ U₁ := fun h ↦
    Finset.disjoint_left.mp hdisj_U₁A₁₀ (h ▸ hx₁_Q₁) hx₁_A₁₀
  have hQ₁_ne_U₂ : Q₁ ≠ U₂ := fun h ↦
    Finset.disjoint_left.mp hdisj_A₁₀U₂ hx₁_A₁₀ (h ▸ hx₁_Q₁)
  have hQ₂_ne_U₁ : Q₂ ≠ U₁ := fun h ↦
    Finset.disjoint_left.mp hdisj_U₁A₂₀ (h ▸ hx₂_Q₂) hx₂_A₂₀
  have hQ₂_ne_U₂ : Q₂ ≠ U₂ := fun h ↦
    Finset.disjoint_left.mp hdisj_U₂A₂₀ (h ▸ hx₂_Q₂) hx₂_A₂₀
  have hQ₁_sub : Q₁ ⊆ A₁₀ := by
    obtain ⟨b, hb, _, _⟩ := inducedCyclePartition_part_eq_cyclicInterval hk hPne hQ₁_mem
    have hprev : a₁ + ((s₁ - 1 : ℕ) : ZMod k) ∉ Q₁ :=
      Finset.disjoint_left.mp (Pcyc.disjoint hU₁ hQ₁_mem hQ₁_ne_U₁.symm)
        (by rw [ha₁]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
    have hnext : a₁ + ((s₁ + d₁ : ℕ) : ZMod k) ∉ Q₁ :=
      Finset.disjoint_left.mp (Pcyc.disjoint hU₂ hQ₁_mem hQ₁_ne_U₂.symm)
        (by rw [ha₂_eq]; exact ha₂_mem)
    have hsub := cyclicInterval_subset_Ioo' hb (by omega : s₁ - 1 < s₁)
      (by omega : s₁ < s₁ + d₁) hx₁_Q₁ hprev hnext
    refine hsub.trans fun y hy ↦ ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_Ioo] at ht
    refine Finset.mem_image.mpr ⟨t - s₁, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.add_sub_cancel' (by omega)]
  have hQ₂_sub : Q₂ ⊆ A₂₀ := by
    obtain ⟨b, hb, _, _⟩ := inducedCyclePartition_part_eq_cyclicInterval hk hPne hQ₂_mem
    have hprev : a₁ + ((s₁ + d₁ + s₂ - 1 : ℕ) : ZMod k) ∉ Q₂ := by
      refine Finset.disjoint_left.mp (Pcyc.disjoint hU₂ hQ₂_mem hQ₂_ne_U₂.symm) ?_
      rw [hU₂_pre]
      exact Finset.mem_image.mpr ⟨s₂ - 1, Finset.mem_range.mpr (by omega),
        by rw [show s₁ + d₁ + (s₂ - 1) = s₁ + d₁ + s₂ - 1 by omega]⟩
    have hnext : a₁ + ((s₁ + d₁ + s₂ + d₂ : ℕ) : ZMod k) ∉ Q₂ := by
      have heq : a₁ + ((s₁ + d₁ + s₂ + d₂ : ℕ) : ZMod k) = a₁ := by
        rw [hsum_k, ZMod.natCast_self, add_zero]
      rw [heq]
      exact Finset.disjoint_left.mp (Pcyc.disjoint hU₁ hQ₂_mem hQ₂_ne_U₁.symm) ha₁_mem
    have hsub := cyclicInterval_subset_Ioo' hb (by omega : s₁ + d₁ + s₂ - 1 < s₁ + d₁ + s₂)
      (by omega : s₁ + d₁ + s₂ < s₁ + d₁ + s₂ + d₂) hx₂_Q₂ hprev hnext
    refine hsub.trans fun y hy ↦ ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_Ioo] at ht
    refine Finset.mem_image.mpr ⟨t - (s₁ + d₁ + s₂), Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.add_sub_cancel' (by omega)]
  have hQ₁₂_ne : Q₁ ≠ Q₂ := fun h ↦
    Finset.disjoint_left.mp hdisj_A₁₀₂₀ hx₁_A₁₀ (hQ₂_sub (h ▸ hx₁_Q₁))
  have hparts_eq : Pcyc.parts = {U₁, U₂, Q₁, Q₂} := by
    refine (Finset.eq_of_subset_of_card_le (fun U hU ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl | rfl | rfl <;> assumption
    · rw [hcardA, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_pair hQ₁₂_ne]
      · simp [hQ₁_ne_U₂.symm, hQ₂_ne_U₂.symm]
      · simp [hU₁₂_ne, hQ₁_ne_U₁.symm, hQ₂_ne_U₁.symm]
  have hcovQ : ∀ x : ZMod k, x ∈ U₁ ∨ x ∈ U₂ ∨ x ∈ Q₁ ∨ x ∈ Q₂ := fun x ↦ by
    have hx_part : Pcyc.part x ∈ Pcyc.parts := Pcyc.part_mem.mpr (Finset.mem_univ x)
    rw [hparts_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hx_part
    rcases hx_part with h | h | h | h
    · exact Or.inl (h ▸ Pcyc.mem_part (Finset.mem_univ x))
    · exact Or.inr (Or.inl (h ▸ Pcyc.mem_part (Finset.mem_univ x)))
    · exact Or.inr (Or.inr (Or.inl (h ▸ Pcyc.mem_part (Finset.mem_univ x))))
    · exact Or.inr (Or.inr (Or.inr (h ▸ Pcyc.mem_part (Finset.mem_univ x))))
  have hQ₁_eq_A₁₀ : Q₁ = A₁₀ := Finset.Subset.antisymm hQ₁_sub fun x hx ↦ by
    rcases hcovQ x with h | h | h | h
    · exact False.elim (Finset.disjoint_left.mp hdisj_U₁A₁₀ h hx)
    · exact False.elim (Finset.disjoint_left.mp hdisj_A₁₀U₂ hx h)
    · exact h
    · exact False.elim (Finset.disjoint_left.mp hdisj_A₁₀₂₀ hx (hQ₂_sub h))
  have hQ₂_eq_A₂₀ : Q₂ = A₂₀ := Finset.Subset.antisymm hQ₂_sub fun x hx ↦ by
    rcases hcovQ x with h | h | h | h
    · exact False.elim (Finset.disjoint_left.mp hdisj_U₁A₂₀ h hx)
    · exact False.elim (Finset.disjoint_left.mp hdisj_U₂A₂₀ h hx)
    · exact False.elim (Finset.disjoint_left.mp hdisj_A₁₀₂₀ (hQ₁_sub h) hx)
    · exact h
  have hA₁₀_card : A₁₀.card = d₁ := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    have hinj := injOn_add_natCast_range (le_refl k) a₁
      (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) heq
    omega
  have hA₂₀_card : A₂₀.card = d₂ := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    have hinj := injOn_add_natCast_range (le_refl k) a₁
      (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) heq
    omega
  have hd₁_le : d₁ ≤ q := by rw [← hA₁₀_card, ← hQ₁_eq_A₁₀]; exact hUle Q₁ hQ₁_mem
  have hd₂_le : d₂ ≤ q := by rw [← hA₂₀_card, ← hQ₂_eq_A₂₀]; exact hUle Q₂ hQ₂_mem
  have hd₁_eq : d₁ = q := by omega
  have hd₂_eq : d₂ = q := by omega
  have hs₁₂_eq : s₁ + s₂ = q + 1 := by omega
  let A₁ : Finset (ZMod k) :=
    (Finset.range q).image fun t : ℕ ↦ a₁ + ((s₁ + t : ℕ) : ZMod k)
  let A₂ : Finset (ZMod k) :=
    (Finset.range q).image fun t : ℕ ↦ a₁ + ((s₁ + q + s₂ + t : ℕ) : ZMod k)
  have hA₁_eq_A₁₀ : A₁ = A₁₀ := by dsimp [A₁, A₁₀]; rw [hd₁_eq]
  have hA₂_eq_A₂₀ : A₂ = A₂₀ := by dsimp [A₂, A₂₀]; rw [hd₁_eq, hd₂_eq]
  have hA₁_card : A₁.card = q := by rw [hA₁_eq_A₁₀, hA₁₀_card, hd₁_eq]
  have hA₂_card : A₂.card = q := by rw [hA₂_eq_A₂₀, hA₂₀_card, hd₂_eq]
  have hU₂_eq' : U₂ = (Finset.range s₂).image fun t : ℕ ↦ a₁ + ((s₁ + q + t : ℕ) : ZMod k) := by
    rw [hU₂_pre, hd₁_eq]
  have hdisj_A₁₂ : Disjoint A₁ A₂ := by rw [hA₁_eq_A₁₀, hA₂_eq_A₂₀]; exact hdisj_A₁₀₂₀
  have hA₁_in_parts : A₁ ∈ Pcyc.parts := by rw [hA₁_eq_A₁₀, ← hQ₁_eq_A₁₀]; exact hQ₁_mem
  have hA₂_in_parts : A₂ ∈ Pcyc.parts := by rw [hA₂_eq_A₂₀, ← hQ₂_eq_A₂₀]; exact hQ₂_mem
  have hdisj_UA₁' : Disjoint U₁ A₁ := by rw [hA₁_eq_A₁₀]; exact hdisj_U₁A₁₀
  have hdisj_U₂A₁ : Disjoint U₂ A₁ := by rw [hA₁_eq_A₁₀]; exact hdisj_A₁₀U₂.symm
  have hdisj_U₁A₂ : Disjoint U₁ A₂ := by rw [hA₂_eq_A₂₀]; exact hdisj_U₁A₂₀
  have hdisj_U₂A₂ : Disjoint U₂ A₂ := by rw [hA₂_eq_A₂₀]; exact hdisj_U₂A₂₀
  have hx₁_in_A₁ : a₁ + (s₁ : ZMod k) ∈ A₁ :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  have hx₂_in_A₂ : a₁ + ((s₁ + q + s₂ : ℕ) : ZMod k) ∈ A₂ :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  have hadd_pred : ∀ {n : ℕ}, 1 ≤ n →
      a₁ + ((n - 1 : ℕ) : ZMod k) + 1 = a₁ + (n : ZMod k) := by
    intro n hn
    have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    calc a₁ + ((n - 1 : ℕ) : ZMod k) + 1
        = a₁ + ((n - 1 + 1 : ℕ) : ZMod k) := by push_cast; ring
      _ = a₁ + (n : ZMod k) := by rw [h1]
  have hno_share : ∀ W ∈ P.parts,
      ¬ (U₁ ⊆ W.image (zmodFin hk).symm ∧ A₁ ⊆ W.image (zmodFin hk).symm) ∧
      ¬ (A₁ ⊆ W.image (zmodFin hk).symm ∧ U₂ ⊆ W.image (zmodFin hk).symm) ∧
      ¬ (U₂ ⊆ W.image (zmodFin hk).symm ∧ A₂ ⊆ W.image (zmodFin hk).symm) ∧
      ¬ (A₂ ⊆ W.image (zmodFin hk).symm ∧ U₁ ⊆ W.image (zmodFin hk).symm) ∧
      ¬ (A₁ ⊆ W.image (zmodFin hk).symm ∧ A₂ ⊆ W.image (zmodFin hk).symm) := by
    intro W hW
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨hsubU, hsubA⟩
      have hne : U₁ ≠ A₁ := fun h ↦
        Finset.disjoint_left.mp hdisj_UA₁' ha₁_mem (h ▸ ha₁_mem)
      exact inducedCyclePartition_not_adj_of_ne_of_subset hk P hW hU₁ hA₁_in_parts hne hsubU hsubA
        (x := a₁ + ((s₁ - 1 : ℕ) : ZMod k))
        (by rw [ha₁]; exact Finset.mem_image.mpr ⟨s₁ - 1, Finset.mem_range.mpr (by omega), rfl⟩)
        (by rw [hadd_pred hs₁_pos]; exact hx₁_in_A₁)
    · rintro ⟨hsubA, hsubU⟩
      have hne : A₁ ≠ U₂ := fun h ↦
        Finset.disjoint_left.mp hdisj_U₂A₁ ha₂_mem (h ▸ ha₂_mem)
      exact inducedCyclePartition_not_adj_of_ne_of_subset hk P hW hA₁_in_parts hU₂ hne hsubA hsubU
        (x := a₁ + ((s₁ + q - 1 : ℕ) : ZMod k))
        (by dsimp only [A₁]
            refine Finset.mem_image.mpr ⟨q - 1, Finset.mem_range.mpr (by omega), ?_⟩
            congr 2; omega)
        (by rw [hadd_pred (by omega), hU₂_eq']
            exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩)
    · rintro ⟨hsubU, hsubA⟩
      have hne : U₂ ≠ A₂ := fun h ↦
        Finset.disjoint_left.mp hdisj_U₂A₂ ha₂_mem (h ▸ ha₂_mem)
      exact inducedCyclePartition_not_adj_of_ne_of_subset hk P hW hU₂ hA₂_in_parts hne hsubU hsubA
        (x := a₁ + ((s₁ + q + s₂ - 1 : ℕ) : ZMod k))
        (by rw [hU₂_eq']
            refine Finset.mem_image.mpr ⟨s₂ - 1, Finset.mem_range.mpr (by omega), ?_⟩
            congr 2; omega)
        (by rw [hadd_pred (by omega)]; exact hx₂_in_A₂)
    · rintro ⟨hsubA, hsubU⟩
      have hne : A₂ ≠ U₁ := fun h ↦
        Finset.disjoint_left.mp hdisj_U₁A₂ ha₁_mem (h ▸ ha₁_mem)
      have hlast : a₁ + ((s₁ + q + s₂ + q - 1 : ℕ) : ZMod k) + 1 = a₁ := by
        have hk' : s₁ + q + s₂ + q - 1 + 1 = k := by omega
        calc a₁ + ((s₁ + q + s₂ + q - 1 : ℕ) : ZMod k) + 1
            = a₁ + ((s₁ + q + s₂ + q - 1 + 1 : ℕ) : ZMod k) := by push_cast; ring
          _ = a₁ + (k : ZMod k) := by rw [hk']
          _ = a₁ := by rw [ZMod.natCast_self, add_zero]
      exact inducedCyclePartition_not_adj_of_ne_of_subset hk P hW hA₂_in_parts hU₁ hne hsubA hsubU
        (x := a₁ + ((s₁ + q + s₂ + q - 1 : ℕ) : ZMod k))
        (by dsimp only [A₂]
            refine Finset.mem_image.mpr ⟨q - 1, Finset.mem_range.mpr (by omega), ?_⟩
            congr 2; omega)
        (by rw [hlast]; exact ha₁_mem)
    · rintro ⟨hsubA₁, hsubA₂⟩
      have hne : A₁ ≠ A₂ := fun h ↦
        Finset.disjoint_left.mp hdisj_A₁₂ hx₁_in_A₁ (h ▸ hx₁_in_A₁)
      have hgt₁ := ha3 W hW A₁ hA₁_in_parts A₂ hA₂_in_parts hne hsubA₁ hsubA₂
        (a₁ + (s₁ : ZMod k)) hx₁_in_A₁
        (a₁ + ((s₁ + q + s₂ + q - 1 : ℕ) : ZMod k))
        (by dsimp only [A₂]
            refine Finset.mem_image.mpr ⟨q - 1, Finset.mem_range.mpr (by omega), ?_⟩
            congr 2; omega)
      have hsub1 : (a₁ + (s₁ : ZMod k)) - (a₁ + ((s₁ + q + s₂ + q - 1 : ℕ) : ZMod k)) =
          ((s₁ + 1 : ℕ) : ZMod k) := by
        have hk_cast : (k : ZMod k) = ((s₁ + q + s₂ + q - 1 + 1 : ℕ) : ZMod k) := by
          congr 1; omega
        calc (a₁ + (s₁ : ZMod k)) - (a₁ + ((s₁ + q + s₂ + q - 1 : ℕ) : ZMod k))
            = (a₁ + (k : ZMod k) + (s₁ : ZMod k)) -
                (a₁ + ((s₁ + q + s₂ + q - 1 : ℕ) : ZMod k)) := by
              rw [ZMod.natCast_self, add_zero]
          _ = ((s₁ + 1 : ℕ) : ZMod k) := by rw [hk_cast]; push_cast; ring
      rw [hsub1, ZMod.val_natCast_of_lt (by omega)] at hgt₁
      have hgt₂ := ha3 W hW A₂ hA₂_in_parts A₁ hA₁_in_parts hne.symm hsubA₂ hsubA₁
        (a₁ + ((s₁ + q + s₂ : ℕ) : ZMod k)) hx₂_in_A₂
        (a₁ + ((s₁ + q - 1 : ℕ) : ZMod k))
        (by dsimp only [A₁]
            refine Finset.mem_image.mpr ⟨q - 1, Finset.mem_range.mpr (by omega), ?_⟩
            congr 2; omega)
      have hsub2 : (a₁ + ((s₁ + q + s₂ : ℕ) : ZMod k)) -
          (a₁ + ((s₁ + q - 1 : ℕ) : ZMod k)) = ((s₂ + 1 : ℕ) : ZMod k) := by
        have hnat : s₁ + q + s₂ = (s₁ + q - 1) + (s₂ + 1) := by omega
        rw [hnat]
        push_cast
        ring
      rw [hsub2, ZMod.val_natCast_of_lt (by omega)] at hgt₂
      omega
  have hcov : ∀ x : ZMod k, x ∈ U₁ ∨ x ∈ U₂ ∨ x ∈ A₁ ∨ x ∈ A₂ := fun x ↦ by
    simpa only [hQ₁_eq_A₁₀, hQ₂_eq_A₂₀, ← hA₁_eq_A₁₀, ← hA₂_eq_A₂₀] using hcovQ x
  have hmem_iff_bounds :
      (∀ x : ZMod k, x ∈ U₁ ↔ (x - a₁).val < s₁) ∧
      (∀ x : ZMod k, x ∈ U₂ ↔ s₁ + q ≤ (x - a₁).val ∧ (x - a₁).val ≤ 2 * q) := by
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [ha₁, Finset.mem_image]
      constructor
      · rintro ⟨r, hr, rfl⟩
        rw [Finset.mem_range] at hr
        rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
        exact hr
      · intro hlt
        exact ⟨(x - a₁).val, Finset.mem_range.mpr hlt,
          by rw [ZMod.natCast_zmod_val, add_sub_cancel]⟩
    · rw [hU₂_eq', Finset.mem_image]
      constructor
      · rintro ⟨r, hr, rfl⟩
        rw [Finset.mem_range] at hr
        rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
        omega
      · intro ⟨hlo, hhi⟩
        refine ⟨(x - a₁).val - (s₁ + q), Finset.mem_range.mpr (by omega), ?_⟩
        have heq : s₁ + q + ((x - a₁).val - (s₁ + q)) = (x - a₁).val := by omega
        rw [heq, ZMod.natCast_zmod_val, add_sub_cancel]
  suffices hparts : ∀ j : ZMod k,
      inSamePart P (zmodFin hk j) (zmodFin hk (j + ((q + 2 : ℕ) : ZMod k))) ↔
        (j ∈ U₁ ∧ j + ((q + 2 : ℕ) : ZMod k) ∈ U₂) ∨
          (j ∈ U₂ ∧ j + ((q + 2 : ℕ) : ZMod k) ∈ U₁) by
    refine ⟨a₁, s₁, hs₁_pos, hs₁_le, fun j ↦ ?_⟩
    simpa only [hmem_iff_bounds.1, hmem_iff_bounds.2, and_assoc] using hparts j
  intro j
  let j' := j + ((q + 2 : ℕ) : ZMod k)
  change inSamePart P (zmodFin hk j) (zmodFin hk j') ↔ (j ∈ U₁ ∧ j' ∈ U₂) ∨ (j ∈ U₂ ∧ j' ∈ U₁)
  constructor
  · intro hj_same
    obtain ⟨W, hW, hjW, hj'W⟩ := hj_same
    have hsubJ := part_subset_of_mem_part hk hW hjW
    have hsubJ' := part_subset_of_mem_part hk hW hj'W
    have hnot_eq : ∀ U ∈ Pcyc.parts, U.card ≤ q → ¬ (j ∈ U ∧ j' ∈ U) := by
      intro U hU hUcard ⟨hjU, hj'U⟩
      obtain ⟨a, ha, _, _⟩ := inducedCyclePartition_part_eq_cyclicInterval hk hPne hU
      rw [ha, Finset.mem_image] at hjU hj'U
      obtain ⟨r₁, hr₁, hr₁_eq⟩ := hjU
      obtain ⟨r₂, hr₂, hr₂_eq⟩ := hj'U
      rw [Finset.mem_range] at hr₁ hr₂
      have hdiff : ((q + 2 : ℕ) : ZMod k) = (r₂ : ZMod k) - (r₁ : ZMod k) := by
        calc ((q + 2 : ℕ) : ZMod k) = j' - j := by dsimp [j']; ring
          _ = (a + (r₂ : ZMod k)) - (a + (r₁ : ZMod k)) := by rw [← hr₁_eq, ← hr₂_eq]
          _ = (r₂ : ZMod k) - (r₁ : ZMod k) := by ring
      rcases le_or_gt r₁ r₂ with hle | hgt
      · have hsub_eq : ((q + 2 : ℕ) : ZMod k) = ((r₂ - r₁ : ℕ) : ZMod k) := by
          rw [Nat.cast_sub hle, hdiff]
        have hval := congrArg ZMod.val hsub_eq
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
        omega
      · have hzero : ((q + 2 + (r₁ - r₂) : ℕ) : ZMod k) = 0 := by
          rw [Nat.cast_add, Nat.cast_sub hgt.le, hdiff]
          ring
        exact natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega) hzero
    obtain ⟨hno1, hno2, hno3, hno4, hno5⟩ := hno_share W hW
    have hj_sub : ∀ U ∈ Pcyc.parts, j ∈ U → U ⊆ W.image (zmodFin hk).symm := fun U hU hjU ↦
      (Pcyc.part_eq_of_mem hU hjU) ▸ hsubJ
    have hj'_sub : ∀ U ∈ Pcyc.parts, j' ∈ U → U ⊆ W.image (zmodFin hk).symm := fun U hU hj'U ↦
      (Pcyc.part_eq_of_mem hU hj'U) ▸ hsubJ'
    rcases hcov j with hj | hj | hj | hj <;> rcases hcov j' with hj' | hj' | hj' | hj'
    · exact False.elim (hnot_eq U₁ hU₁ hs₁_le ⟨hj, hj'⟩)
    · exact Or.inl ⟨hj, hj'⟩
    · exact False.elim (hno1 ⟨hj_sub U₁ hU₁ hj, hj'_sub A₁ hA₁_in_parts hj'⟩)
    · exact False.elim (hno4 ⟨hj'_sub A₂ hA₂_in_parts hj', hj_sub U₁ hU₁ hj⟩)
    · exact Or.inr ⟨hj, hj'⟩
    · exact False.elim (hnot_eq U₂ hU₂ hs₂_le ⟨hj, hj'⟩)
    · exact False.elim (hno2 ⟨hj'_sub A₁ hA₁_in_parts hj', hj_sub U₂ hU₂ hj⟩)
    · exact False.elim (hno3 ⟨hj_sub U₂ hU₂ hj, hj'_sub A₂ hA₂_in_parts hj'⟩)
    · exact False.elim (hno1 ⟨hj'_sub U₁ hU₁ hj', hj_sub A₁ hA₁_in_parts hj⟩)
    · exact False.elim (hno2 ⟨hj_sub A₁ hA₁_in_parts hj, hj'_sub U₂ hU₂ hj'⟩)
    · exact False.elim (hnot_eq A₁ hA₁_in_parts (hA₁_card.le) ⟨hj, hj'⟩)
    · exact False.elim (hno5 ⟨hj_sub A₁ hA₁_in_parts hj, hj'_sub A₂ hA₂_in_parts hj'⟩)
    · exact False.elim (hno4 ⟨hj_sub A₂ hA₂_in_parts hj, hj'_sub U₁ hU₁ hj'⟩)
    · exact False.elim (hno3 ⟨hj'_sub U₂ hU₂ hj', hj_sub A₂ hA₂_in_parts hj⟩)
    · exact False.elim (hno5 ⟨hj'_sub A₁ hA₁_in_parts hj', hj_sub A₂ hA₂_in_parts hj⟩)
    · exact False.elim (hnot_eq A₂ hA₂_in_parts (hA₂_card.le) ⟨hj, hj'⟩)
  · rintro (⟨hj, hj'⟩ | ⟨hj, hj'⟩)
    · have hjV := hsub₁ hj
      have hj'V := hsub₂ hj'
      rw [Finset.mem_image] at hjV hj'V
      obtain ⟨v₁, hv₁, hv₁_eq⟩ := hjV
      obtain ⟨v₂, hv₂, hv₂_eq⟩ := hj'V
      have hv₁' : zmodFin hk j = v₁ := by rw [← hv₁_eq, zmodFin_apply_symm]
      have hv₂' : zmodFin hk j' = v₂ := by rw [← hv₂_eq, zmodFin_apply_symm]
      exact ⟨V, hV, hv₁' ▸ hv₁, hv₂' ▸ hv₂⟩
    · have hjV := hsub₂ hj
      have hj'V := hsub₁ hj'
      rw [Finset.mem_image] at hjV hj'V
      obtain ⟨v₁, hv₁, hv₁_eq⟩ := hjV
      obtain ⟨v₂, hv₂, hv₂_eq⟩ := hj'V
      have hv₁' : zmodFin hk j = v₁ := by rw [← hv₁_eq, zmodFin_apply_symm]
      have hv₂' : zmodFin hk j' = v₂ := by rw [← hv₂_eq, zmodFin_apply_symm]
      exact ⟨V, hV, hv₁' ▸ hv₁, hv₂' ▸ hv₂⟩

private noncomputable def altSign {k : ℕ} (i : ZMod k) : ℝ :=
  if i.val % 2 = 0 then 1 else -1

private lemma altSign_add_eq_zero {k : ℕ} [NeZero k] (hk2 : k % 2 = 0)
    (a : ZMod k) {d₁ d₂ : ℕ} (hodd : (d₁ + d₂) % 2 = 1) :
    altSign (a + (d₁ : ZMod k)) + altSign (a + (d₂ : ZMod k)) = 0 := by
  have hmod : ∀ d : ℕ, (a + (d : ZMod k)).val % 2 = (a.val + d) % 2 := fun d ↦ by
    rw [ZMod.val_add, ZMod.val_natCast]
    obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hk2
    have hm1 : ∀ x : ℕ, (x % (2 * m)) % 2 = x % 2 :=
      fun x ↦ Nat.mod_mod_of_dvd x ⟨m, rfl⟩
    rw [hm1 (a.val + d % (2 * m)), Nat.add_mod, hm1 d, ← Nat.add_mod]
  simp only [altSign, hmod d₁, hmod d₂]
  by_cases h1 : (a.val + d₁) % 2 = 0
  · have h2 : (a.val + d₂) % 2 ≠ 0 := by omega
    simp [h1, h2]
  · have h2 : (a.val + d₂) % 2 = 0 := by omega
    simp [h1, h2]

private lemma condA_altSign_sum_eq_zero {k q : ℕ} (hq5 : 5 ≤ q) (hq_odd : q % 2 = 1)
    (hk3 : k = 3 * q + 1) (a₁ : ZMod k) {s₁ : ℕ} (hs₁_pos : 1 ≤ s₁) (hs₁_le : s₁ ≤ q) :
    ∑ t ∈ Finset.range k,
      (if ((t < s₁ ∧
            s₁ + q ≤ (a₁ + (t : ZMod k) + ((q + 2 : ℕ) : ZMod k) - a₁).val ∧
            (a₁ + (t : ZMod k) + ((q + 2 : ℕ) : ZMod k) - a₁).val ≤ 2 * q) ∨
          (s₁ + q ≤ t ∧ t ≤ 2 * q ∧
            (a₁ + (t : ZMod k) + ((q + 2 : ℕ) : ZMod k) - a₁).val < s₁))
        then altSign (a₁ + (t : ZMod k)) else 0) = 0 := by
  let _ : NeZero k := ⟨by omega⟩
  have hk2 : k % 2 = 0 := by omega
  have hval_shift : ∀ t : ℕ,
      (a₁ + (t : ZMod k) + ((q + 2 : ℕ) : ZMod k) - a₁).val = (t + q + 2) % k := fun t ↦ by
    have heq : a₁ + (t : ZMod k) + ((q + 2 : ℕ) : ZMod k) - a₁ =
        ((t + q + 2 : ℕ) : ZMod k) := by
      push_cast; ring
    rw [heq, ZMod.val_natCast]
  have hval_eval : ∀ t < k,
      (a₁ + (t : ZMod k) + ((q + 2 : ℕ) : ZMod k) - a₁).val =
        if t < 2 * q - 1 then t + q + 2 else t - (2 * q - 1) := fun t ht ↦ by
    rw [hval_shift t]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega)]
      have hsub : t + q + 2 - k = t - (2 * q - 1) := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
  let P : ℕ → Prop := fun t ↦
    (t < s₁ ∧
      s₁ + q ≤ (a₁ + (t : ZMod k) + ((q + 2 : ℕ) : ZMod k) - a₁).val ∧
      (a₁ + (t : ZMod k) + ((q + 2 : ℕ) : ZMod k) - a₁).val ≤ 2 * q) ∨
    (s₁ + q ≤ t ∧ t ≤ 2 * q ∧
      (a₁ + (t : ZMod k) + ((q + 2 : ℕ) : ZMod k) - a₁).val < s₁)
  change ∑ t ∈ Finset.range k, (if P t then altSign (a₁ + (t : ZMod k)) else 0) = 0
  have hfilter_sum : ∀ (S : Finset ℕ), (∀ t ∈ S, t < k) →
      (∀ t < k, P t ↔ t ∈ S) →
      ∑ t ∈ Finset.range k, (if P t then altSign (a₁ + (t : ZMod k)) else 0) =
        ∑ t ∈ S, altSign (a₁ + (t : ZMod k)) := by
    intro S hsub hiff
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨ht, hPt⟩ ↦ (hiff t ht).mp hPt,
      fun htS ↦ ⟨hsub t htS, (hiff t (hsub t htS)).mpr htS⟩⟩
  rcases Nat.eq_or_lt_of_le hs₁_pos with rfl | hs₁_ge2
  · rw [hfilter_sum ({0, 2 * q - 1} : Finset ℕ)
      (fun t ht ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at ht; omega)
      (fun t ht ↦ by
        dsimp only [P]
        rw [hval_eval t ht]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        split_ifs <;> omega)]
    rw [Finset.sum_pair (by omega)]
    exact altSign_add_eq_zero hk2 a₁ (by omega : (0 + (2 * q - 1)) % 2 = 1)
  · rcases Nat.eq_or_lt_of_le hs₁_le with hs₁_q | hs₁_lt
    · rw [hfilter_sum ({q - 2, 2 * q} : Finset ℕ)
        (fun t ht ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at ht; omega)
        (fun t ht ↦ by
          dsimp only [P]
          rw [hval_eval t ht]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          split_ifs <;> omega)]
      rw [Finset.sum_pair (by omega)]
      exact altSign_add_eq_zero hk2 a₁ (by omega : ((q - 2) + 2 * q) % 2 = 1)
    · have hS :
          ∑ t ∈ ({s₁ - 2, s₁ - 1, 2 * q - 1, 2 * q} : Finset ℕ),
            altSign (a₁ + (t : ZMod k)) = 0 := by
        rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
          Finset.sum_pair (by omega)]
        have h1 := altSign_add_eq_zero hk2 a₁ (d₁ := s₁ - 2) (d₂ := s₁ - 1) (by omega)
        have h2 := altSign_add_eq_zero hk2 a₁ (d₁ := 2 * q - 1) (d₂ := 2 * q) (by omega)
        linarith
      rw [hfilter_sum ({s₁ - 2, s₁ - 1, 2 * q - 1, 2 * q} : Finset ℕ)
        (fun t ht ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at ht; omega)
        (fun t ht ↦ by
          dsimp only [P]
          rw [hval_eval t ht]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          split_ifs <;> omega)]
      exact hS

/-- Necessity of Condition `(ii)` of Theorem `thm:main-theorem`: if the $q$-chorded $k$-cycle
inequality induces a facet of $\mathrm{CP}_k$ and $k = 3q + 1$, then $q = 3$ or $q$ is even. -/
theorem three_mul_add_one_cond_of_inducesFacet {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (hf : InducesFacet (qChordedCycleVec k q hq2 hqk) (qChordedCycleRHS k q))
    (hk3 : k = 3 * q + 1) :
    q = 3 ∨ Even q := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hq3, hnot_even⟩ := hnot
  have hq_odd : q % 2 = 1 := by
    obtain ⟨r, hr⟩ := hnot_even
    omega
  have hq5 : 5 ≤ q := by omega
  let _ : NeZero k := ⟨by omega⟩
  let hk : 2 ≤ k := by omega
  have hq2_ne : ((q + 2 : ℕ) : ZMod k) ≠ 0 :=
    natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)
  let a := qChordedCycleVec k q hq2 hqk
  let α := qChordedCycleRHS k q
  let b : CompleteEdge k → ℝ :=
    ∑ i : ZMod k, Pi.single (chordEdge hk i ((q + 2 : ℕ) : ZMod k) hq2_ne) (altSign i)
  refine not_inducesFacet_of_partition_equation (a := a) (b := b) (α := α) (β := 0)
    (qChordedCycle_valid k q hq2 hqk) (fun P hP ↦ ?_) ?_ hf
  · have hb_dot : b ⬝ᵥ partitionVec P =
        ∑ i : ZMod k,
          if inSamePart P (zmodFin hk i) (zmodFin hk (i + ((q + 2 : ℕ) : ZMod k)))
          then altSign i else 0 := by
      simp only [b, dotProduct, Finset.sum_apply, Pi.single_apply, Finset.sum_mul, ite_mul,
        zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single (chordEdge hk i ((q + 2 : ℕ) : ZMod k) hq2_ne)]
      · simp only [↓reduceIte, chordEdge_def, partitionVec_edgePair, mul_ite, mul_one, mul_zero]
      · intro e _ he
        simp only [he, ↓reduceIte]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hb_dot]
    by_cases hex : ∃ i₀ : ZMod k,
        inSamePart P (zmodFin hk i₀) (zmodFin hk (i₀ + ((q + 2 : ℕ) : ZMod k)))
    · obtain ⟨i₀, hi₀⟩ := hex
      rcases (qChordedCycle_eq_iff hq2 hqk P).mp hP with hA | hB
      · obtain ⟨a₁, s₁, hs₁_pos, hs₁_le, hiff⟩ := condA_four_block_structure hq2 hk3 hA i₀ hi₀
        have hcongr :
            (∑ i : ZMod k,
              if inSamePart P (zmodFin hk i) (zmodFin hk (i + ((q + 2 : ℕ) : ZMod k)))
              then altSign i else 0) =
            ∑ i : ZMod k,
              if (((i - a₁).val < s₁ ∧
                    s₁ + q ≤ (i + ((q + 2 : ℕ) : ZMod k) - a₁).val ∧
                    (i + ((q + 2 : ℕ) : ZMod k) - a₁).val ≤ 2 * q) ∨
                  (s₁ + q ≤ (i - a₁).val ∧ (i - a₁).val ≤ 2 * q ∧
                    (i + ((q + 2 : ℕ) : ZMod k) - a₁).val < s₁))
              then altSign i else 0 :=
          Finset.sum_congr rfl fun i _ ↦ if_congr (hiff i) rfl rfl
        rw [hcongr]
        have hshift :
            (∑ i : ZMod k,
              if (((i - a₁).val < s₁ ∧
                    s₁ + q ≤ (i + ((q + 2 : ℕ) : ZMod k) - a₁).val ∧
                    (i + ((q + 2 : ℕ) : ZMod k) - a₁).val ≤ 2 * q) ∨
                  (s₁ + q ≤ (i - a₁).val ∧ (i - a₁).val ≤ 2 * q ∧
                    (i + ((q + 2 : ℕ) : ZMod k) - a₁).val < s₁))
              then altSign i else 0) =
            ∑ x : ZMod k,
              if (((x.val < s₁ ∧
                    s₁ + q ≤ (a₁ + x + ((q + 2 : ℕ) : ZMod k) - a₁).val ∧
                    (a₁ + x + ((q + 2 : ℕ) : ZMod k) - a₁).val ≤ 2 * q) ∨
                  (s₁ + q ≤ x.val ∧ x.val ≤ 2 * q ∧
                    (a₁ + x + ((q + 2 : ℕ) : ZMod k) - a₁).val < s₁)))
              then altSign (a₁ + x) else 0 := by
          refine Fintype.sum_equiv (Equiv.addLeft a₁).symm _ _ fun i ↦ ?_
          simp only [Equiv.addLeft_symm_apply, neg_add_eq_sub, add_sub_cancel]
        rw [hshift]
        have hrange :
            (∑ x : ZMod k,
              if (((x.val < s₁ ∧
                    s₁ + q ≤ (a₁ + x + ((q + 2 : ℕ) : ZMod k) - a₁).val ∧
                    (a₁ + x + ((q + 2 : ℕ) : ZMod k) - a₁).val ≤ 2 * q) ∨
                  (s₁ + q ≤ x.val ∧ x.val ≤ 2 * q ∧
                    (a₁ + x + ((q + 2 : ℕ) : ZMod k) - a₁).val < s₁)))
              then altSign (a₁ + x) else 0) =
            ∑ t ∈ Finset.range k,
              if ((t < s₁ ∧
                    s₁ + q ≤ (a₁ + (t : ZMod k) + ((q + 2 : ℕ) : ZMod k) - a₁).val ∧
                    (a₁ + (t : ZMod k) + ((q + 2 : ℕ) : ZMod k) - a₁).val ≤ 2 * q) ∨
                  (s₁ + q ≤ t ∧ t ≤ 2 * q ∧
                    (a₁ + (t : ZMod k) + ((q + 2 : ℕ) : ZMod k) - a₁).val < s₁))
              then altSign (a₁ + (t : ZMod k)) else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Fintype.sum_equiv (zmodFin hk) _ _ fun x ↦ ?_
          simp only [zmodFin_apply_val, ZMod.natCast_zmod_val]
        rw [hrange]
        exact condA_altSign_sum_eq_zero hq5 hq_odd hk3 a₁ hs₁_pos hs₁_le
      · exact False.elim (not_condB_of_inSamePart_add_q_add_two hq2 hk3 hB i₀ hi₀)
    · push Not at hex
      exact Finset.sum_eq_zero fun i _ ↦ by simp only [hex i, ↓reduceIte]
  · rintro ⟨c, hbc⟩
    let e₀ := chordEdge hk 0 ((q + 2 : ℕ) : ZMod k) hq2_ne
    have he₀_uniq : ∀ i : ZMod k,
        chordEdge hk i ((q + 2 : ℕ) : ZMod k) hq2_ne = e₀ ↔ i = 0 := fun i ↦ by
      rw [chordEdge_eq_iff]
      constructor
      · rintro (⟨rfl, -⟩ | ⟨-, hneg⟩)
        · rfl
        · exfalso
          have h2q4 : ((2 * (q + 2) : ℕ) : ZMod k) = 0 := by
            calc ((2 * (q + 2) : ℕ) : ZMod k)
                = ((q + 2 : ℕ) : ZMod k) + ((q + 2 : ℕ) : ZMod k) := by push_cast; ring
              _ = 0 := eq_neg_iff_add_eq_zero.mp hneg
          exact natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega) h2q4
      · rintro rfl; exact Or.inl ⟨rfl, rfl⟩
    have hb0 : b e₀ = 1 := by
      simp only [b, Finset.sum_apply, Pi.single_apply]
      rw [Finset.sum_eq_single 0]
      · dsimp only [e₀]
        simp only [↓reduceIte, altSign, ZMod.val_zero, Nat.zero_mod]
      · intro i _ hi
        rw [ite_eq_right]
        intro heq
        exact absurd ((he₀_uniq i).mp heq.symm) hi
      · intro h0
        exact absurd (Finset.mem_univ 0) h0
    have ha0 : a e₀ = 0 := by
      have hne_q : q + 2 ≠ q := by omega
      have h := qChordedCycleVec_chordEdge_of_ne hq2 hqk hk 0 (p := q + 2)
        (by omega) (by omega) hne_q hq2_ne
      simp only [show q + 2 ≠ 1 by omega, ↓reduceIte] at h
      exact h
    have hcon := congrFun hbc e₀
    simp only [Pi.smul_apply, smul_eq_mul, hb0, ha0, mul_zero] at hcon
    norm_num at hcon

end NecessityThreeMulAddOne

end Papers.arxiv_2411_03407
