module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannik Irmai, Lucas Fabian Naumann, Bjoern
   Andres, "Chorded cycle facets of the clique partitioning polytope", arXiv:2411.03407 (v3),
   https://arxiv.org/abs/2411.03407. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03407.CyclePartition

/-!
# Equality Characterization for Chorded Cycle Inequalities

Characterization of the vertex partitions $P$ of $V_k$ whose characteristic vectors $x^P$
attain equality in the $q$-chorded $k$-cycle inequality:

- **Equality conditions**: `CycleEqCondA`, `CycleEqCondB`, and the exact equivalence
  `qChordedCycle_eq_iff` (`lem:part`).
- **Ceiling-division bounds**: `ceil_div_bounds` for $2 \le q$ and $2q \le k$.
- **Non-vacuity benchmark**: `qChordedCycle_witness_seven_three` on $K_7$ with $q = 3$, exhibiting
  explicit partitions satisfying `CycleEqCondA` and `CycleEqCondB` (both attaining equality) and
  the discrete partition $\bot$ attaining strict inequality.

## Source correspondence

- `sections/chorded-cycles.tex` (`arXiv:2411.03407v3`, Section 4,
  `lem:part`): characterization of vertices $x^\Pi$ of $\mathrm{CP}_k$ satisfying
  `\eqref{eq:q-chored-k-cycle}` at equality.
- `sections/appendix.tex` (`arXiv:2411.03407v3`, Appendix A.2):
  proof of `lem:part`.
-/

@[expose] public section

open Finset Set

namespace Papers.arxiv_2411_03407

/-! ### 1. Equality conditions `(a)` and `(b)` of Lemma `lem:part` -/

section CycleEquality

/-- Condition `(a)` of Lemma `lem:part` for equality in the $q$-chorded $k$-cycle inequality. -/
def CycleEqCondA (k q : ℕ) (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (P : Finpartition (Finset.univ : Finset (Fin k))) : Prop :=
  let _ : NeZero k := ⟨by omega⟩
  let hk : 2 ≤ k := by omega
  let parts := (inducedCyclePartition hk P).parts
  parts.card = Nat.ceil ((k : ℝ) / (q : ℝ)) ∧
    (∀ U ∈ parts, U.card ≤ q) ∧
    (∀ V ∈ P.parts, ∀ U₁ ∈ parts, ∀ U₂ ∈ parts, U₁ ≠ U₂ →
      U₁ ⊆ V.image (zmodFin hk).symm → U₂ ⊆ V.image (zmodFin hk).symm →
      ∀ i ∈ U₁, ∀ j ∈ U₂, q < (i - j).val)

/-- Definitional unfolding of `CycleEqCondA`. -/
theorem cycleEqCondA_def (k q : ℕ) (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (P : Finpartition (Finset.univ : Finset (Fin k))) :
    CycleEqCondA k q hq2 hqk P =
      (let _ : NeZero k := ⟨by omega⟩
       let hk : 2 ≤ k := by omega
       let parts := (inducedCyclePartition hk P).parts
       parts.card = Nat.ceil ((k : ℝ) / (q : ℝ)) ∧
         (∀ U ∈ parts, U.card ≤ q) ∧
         (∀ V ∈ P.parts, ∀ U₁ ∈ parts, ∀ U₂ ∈ parts, U₁ ≠ U₂ →
           U₁ ⊆ V.image (zmodFin hk).symm → U₂ ⊆ V.image (zmodFin hk).symm →
           ∀ i ∈ U₁, ∀ j ∈ U₂, q < (i - j).val)) := rfl

/-- Condition `(b)` of Lemma `lem:part` for equality in the $q$-chorded $k$-cycle inequality. -/
def CycleEqCondB (k q : ℕ) (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (P : Finpartition (Finset.univ : Finset (Fin k))) : Prop :=
  let _ : NeZero k := ⟨by omega⟩
  let hk : 2 ≤ k := by omega
  let parts := (inducedCyclePartition hk P).parts
  parts.card = Nat.ceil ((k : ℝ) / (q : ℝ)) - 1 ∧
    (∃ U ∈ parts, U.card = q + 1 ∧ ∀ U' ∈ parts, U' ≠ U → U'.card = q)

/-- Definitional unfolding of `CycleEqCondB`. -/
theorem cycleEqCondB_def (k q : ℕ) (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (P : Finpartition (Finset.univ : Finset (Fin k))) :
    CycleEqCondB k q hq2 hqk P =
      (let _ : NeZero k := ⟨by omega⟩
       let hk : 2 ≤ k := by omega
       let parts := (inducedCyclePartition hk P).parts
       parts.card = Nat.ceil ((k : ℝ) / (q : ℝ)) - 1 ∧
         (∃ U ∈ parts, U.card = q + 1 ∧ ∀ U' ∈ parts, U' ≠ U → U'.card = q)) := rfl

private lemma cyclicInterval_subset_Ioo {k : ℕ} {U : Finset (ZMod k)} {a j : ZMod k}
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

private lemma exists_intermediate_cyclePart {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {P : Finpartition (Finset.univ : Finset (Fin k))}
    (hP : P ≠ Finpartition.indiscrete Finset.univ_nonempty.ne_empty)
    {V : Finset (Fin k)} (hV : V ∈ P.parts)
    {U₁ U₂ : Finset (ZMod k)} (hU₁ : U₁ ∈ (inducedCyclePartition hk P).parts)
    (hU₂ : U₂ ∈ (inducedCyclePartition hk P).parts) (hne : U₁ ≠ U₂)
    (hsub₁ : U₁ ⊆ V.image (zmodFin hk).symm) (hsub₂ : U₂ ⊆ V.image (zmodFin hk).symm)
    {j : ZMod k} {d : ℕ} (hd1 : 1 ≤ d) (hj₁ : j ∈ U₁) (hjd₂ : j + (d : ZMod k) ∈ U₂) :
    2 ≤ d ∧ ∃ W ∈ (inducedCyclePartition hk P).parts,
      W ≠ U₁ ∧ W ≠ U₂ ∧ W ⊆ (Finset.Ioo 0 d).image (fun t : ℕ ↦ j + (t : ZMod k)) := by
  let Pcyc := inducedCyclePartition hk P
  have hd2 : 2 ≤ d := by
    by_contra hd_lt; have hd_eq1 : d = 1 := by omega
    rw [hd_eq1, Nat.cast_one] at hjd₂
    exact inducedCyclePartition_not_adj_of_ne_of_subset hk P hV hU₁ hU₂ hne hsub₁ hsub₂ hj₁ hjd₂
  have hnext : ∀ {n : ℕ}, 1 ≤ n → (j + ((n - 1 : ℕ) : ZMod k)) + 1 = j + (n : ZMod k) :=
    fun {n} hn ↦ by
      calc (j + ((n - 1 : ℕ) : ZMod k)) + 1 = j + ((n - 1 + 1 : ℕ) : ZMod k) := by
            push_cast; ring
        _ = j + (n : ZMod k) := by rw [Nat.sub_add_cancel hn]
  let S := (Finset.Ioo 0 d).filter fun t : ℕ ↦ j + (t : ZMod k) ∉ U₁
  have hSne : S.Nonempty := by
    by_contra hSe; rw [Finset.not_nonempty_iff_eq_empty] at hSe
    have hj_prev : j + ((d - 1 : ℕ) : ZMod k) ∈ U₁ := by
      by_contra hnot
      have hmemS : d - 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hnot⟩
      rw [hSe] at hmemS; exact Finset.notMem_empty _ hmemS
    exact inducedCyclePartition_not_adj_of_ne_of_subset hk P hV hU₁ hU₂ hne hsub₁ hsub₂
      hj_prev ((hnext hd1).symm ▸ hjd₂)
  let m := S.min' hSne
  have hm_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne); rw [Finset.mem_Ioo] at hm_mem
  have hj_prev_U₁ : j + ((m - 1 : ℕ) : ZMod k) ∈ U₁ := by
    rcases eq_or_lt_of_le (by omega : 1 ≤ m) with hm1 | hm1
    · simp [← hm1, hj₁]
    · by_contra hnot
      exact absurd (Finset.min'_le S (m - 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hnot⟩)) (by omega)
  let W := Pcyc.part (j + (m : ZMod k))
  have hW : W ∈ Pcyc.parts := Pcyc.part_mem.mpr (Finset.mem_univ _)
  have hmW : j + (m : ZMod k) ∈ W := Pcyc.mem_part (Finset.mem_univ _)
  have hWU₁ : W ≠ U₁ := fun h ↦ hm_mem.2 (h ▸ hmW)
  have hWU₂ : W ≠ U₂ := fun hWU₂ ↦ inducedCyclePartition_not_adj_of_ne_of_subset hk P hV
    hU₁ hU₂ hne hsub₁ hsub₂ hj_prev_U₁ ((hnext (by omega : 1 ≤ m)).symm ▸ (hWU₂ ▸ hmW))
  have h0W : j + ((0 : ℕ) : ZMod k) ∉ W := by
    simp only [Nat.cast_zero, add_zero]
    exact Finset.disjoint_left.mp (Pcyc.disjoint hU₁ hW hWU₁.symm) hj₁
  have hdW : j + (d : ZMod k) ∉ W :=
    Finset.disjoint_left.mp (Pcyc.disjoint hU₂ hW hWU₂.symm) hjd₂
  obtain ⟨aW, haW, -, -⟩ := inducedCyclePartition_part_eq_cyclicInterval hk hP hW
  exact ⟨hd2, W, hW, hWU₁, hWU₂, cyclicInterval_subset_Ioo haW hm_mem.1.1 hm_mem.1.2 hmW h0W hdW⟩

private lemma cyclicInterval_add_q_lt {k q : ℕ} (hqk : 2 * q ≤ k)
    {U : Finset (ZMod k)} {a : ZMod k}
    (haU : U = (Finset.range U.card).image (fun r : ℕ ↦ a + (r : ZMod k)))
    (hU_bound : U.card ≤ q ∨ (U.card = q + 1 ∧ 2 * q < k))
    {r₁ : ℕ} (hr₁ : r₁ < U.card) (hiq : (a + (r₁ : ZMod k)) + (q : ZMod k) ∈ U) :
    r₁ + q < U.card := by
  rw [haU, Finset.mem_image] at hiq
  obtain ⟨r₂, hr₂, hr₂_eq⟩ := hiq; rw [Finset.mem_range] at hr₂; rw [add_assoc] at hr₂_eq
  have hsub := add_left_cancel hr₂_eq
  rcases le_or_gt r₁ r₂ with hle | hgt
  · have hval := congrArg ZMod.val (by rw [Nat.cast_sub hle, hsub]; ring :
      ((r₂ - r₁ : ℕ) : ZMod k) = (q : ZMod k))
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval; omega
  · exact False.elim (natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)
      (by rw [Nat.cast_add, Nat.cast_sub hgt.le, hsub]; ring :
        ((q + (r₁ - r₂) : ℕ) : ZMod k) = 0))

private lemma cyclicInterval_qChord_card_ge {k q : ℕ} (hqk : 2 * q ≤ k)
    {U : Finset (ZMod k)} {a : ZMod k}
    (haU : U = (Finset.range U.card).image (fun r : ℕ ↦ a + (r : ZMod k)))
    (hUk : U.card < k) :
    U.card - q ≤ (U.filter fun i : ZMod k ↦ i + (q : ZMod k) ∈ U).card := by
  let _ : NeZero k := ⟨by omega⟩
  have hsub : (Finset.range (U.card - q)).image (fun r : ℕ ↦ a + (r : ZMod k)) ⊆
      U.filter fun i : ZMod k ↦ i + (q : ZMod k) ∈ U := by
    intro i hi; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range] at hr; rw [Finset.mem_filter, haU]
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)),
      Finset.mem_image.mpr ⟨r + q, Finset.mem_range.mpr (by omega), by push_cast; ring⟩⟩
  refine le_trans ?_ (Finset.card_le_card hsub)
  rw [Finset.card_image_of_injOn (injOn_add_natCast_range (by omega) a), Finset.card_range]

/-- Elementary ceiling-division bounds for $L = \lceil k / q \rceil$ when $2 \le q$ and
$2q \le k$. -/
theorem ceil_div_bounds {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k) :
    let L := Nat.ceil ((k : ℝ) / (q : ℝ))
    1 ≤ L ∧ (L - 1) * q < k ∧ k ≤ L * q ∧ L < k := by
  intro L
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hL_pos : 0 < L := Nat.ceil_pos.mpr (div_pos hk_pos hq_pos)
  have hk_le : k ≤ L * q := by
    exact_mod_cast ((div_le_iff₀ hq_pos).mp (Nat.le_ceil _) : (k : ℝ) ≤ (L : ℝ) * (q : ℝ))
  have hlt_k : (L - 1) * q < k := by
    have h1 : (L : ℝ) < (k : ℝ) / (q : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (L : ℝ) * (q : ℝ) < (k : ℝ) + (q : ℝ) := by
      calc (L : ℝ) * (q : ℝ) < ((k : ℝ) / (q : ℝ) + 1) * (q : ℝ) :=
            mul_lt_mul_of_pos_right h1 hq_pos
        _ = (k : ℝ) + (q : ℝ) := by field_simp
    exact_mod_cast (by rw [Nat.cast_sub hL_pos, Nat.cast_one]; linarith :
      ((L - 1 : ℕ) : ℝ) * (q : ℝ) < (k : ℝ))
  refine ⟨hL_pos, hlt_k, hk_le, ?_⟩
  obtain ⟨L', hL'⟩ := Nat.exists_eq_succ_of_ne_zero hL_pos.ne'
  rw [hL', Nat.add_sub_cancel L' 1] at hlt_k; rw [hL'] at hk_le ⊢; nlinarith

/-- On the indiscrete partition, the $q$-chorded $k$-cycle vector has dot product `0`. -/
theorem indiscrete_dotProduct_eq_zero {k q : ℕ} [NeZero k] (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k) :
    qChordedCycleVec k q hq2 hqk ⬝ᵥ
      partitionVec (Finpartition.indiscrete
        (Finset.univ_nonempty.ne_empty : (Finset.univ : Finset (Fin k)) ≠ ⊥)) = 0 := by
  let hk : 2 ≤ k := by omega
  let hq0 : (q : ZMod k) ≠ 0 := q_ne_zero_zmod hq2 hqk
  let Pind : Finpartition (Finset.univ : Finset (Fin k)) :=
    Finpartition.indiscrete Finset.univ_nonempty.ne_empty
  have hmem : (Finset.univ : Finset (Fin k)) ∈ Pind.parts :=
    Finpartition.indiscrete_parts (Finset.univ_nonempty.ne_empty :
      (Finset.univ : Finset (Fin k)) ≠ ⊥) ▸ Finset.mem_singleton_self _
  have hsame : ∀ u v : Fin k, inSamePart Pind u v :=
    fun u v ↦ ⟨Finset.univ, hmem, Finset.mem_univ u, Finset.mem_univ v⟩
  dsimp only [Pind] at hsame
  rw [qChordedCycleVec_dotProduct hq2 hqk hk hq0]
  simp only [cycleEdge_def, chordEdge_def, partitionVec_edgePair, hsame, ↓reduceIte, sub_self,
    Finset.sum_const_zero]

private lemma not_mem_self_add_q_of_card_le_q {k q : ℕ} (hqk : 2 * q ≤ k)
    {U : Finset (ZMod k)} {a i : ZMod k}
    (haU : U = (Finset.range U.card).image (fun r : ℕ ↦ a + (r : ZMod k)))
    (hle : U.card ≤ q) (hiU : i ∈ U) (hiqU : i + (q : ZMod k) ∈ U) : False := by
  have hiU' := hiU; rw [haU, Finset.mem_image] at hiU'; obtain ⟨r₁, hr₁, rfl⟩ := hiU'
  have hlt := cyclicInterval_add_q_lt hqk haU (Or.inl hle) (Finset.mem_range.mp hr₁) hiqU
  omega

private lemma eq_of_condA {k q : ℕ} [NeZero k] (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (P : Finpartition (Finset.univ : Finset (Fin k)))
    (hA : CycleEqCondA k q hq2 hqk P) :
    qChordedCycleVec k q hq2 hqk ⬝ᵥ partitionVec P = qChordedCycleRHS k q := by
  let hk : 2 ≤ k := by omega
  let hq0 : (q : ZMod k) ≠ 0 := q_ne_zero_zmod hq2 hqk
  rcases hA with ⟨hcard, hle_q, hsep⟩
  have hP_ne : P ≠ Finpartition.indiscrete Finset.univ_nonempty.ne_empty := by
    rintro rfl; rw [card_parts_inducedCyclePartition_indiscrete hk] at hcard
    have hle := (ceil_div_bounds hq2 hqk).2.2.1; rw [← hcard, one_mul] at hle; omega
  have hno_q : ∀ i : ZMod k, ¬ inSamePart P (zmodFin hk i) (zmodFin hk (i + (q : ZMod k))) := by
    intro i ⟨V, hV, hiV, hiqV⟩
    let Pcyc := inducedCyclePartition hk P
    let U₁ := Pcyc.part i; let U₂ := Pcyc.part (i + (q : ZMod k))
    have hU₁ : U₁ ∈ Pcyc.parts := Pcyc.part_mem.mpr (Finset.mem_univ _)
    have hU₂ : U₂ ∈ Pcyc.parts := Pcyc.part_mem.mpr (Finset.mem_univ _)
    have hiU₁ : i ∈ U₁ := Pcyc.mem_part (Finset.mem_univ _)
    have hiqU₂ : i + (q : ZMod k) ∈ U₂ := Pcyc.mem_part (Finset.mem_univ _)
    have hU_ne : U₁ ≠ U₂ := by
      rintro heq
      obtain ⟨a, haU, -, -⟩ := inducedCyclePartition_part_eq_cyclicInterval hk hP_ne hU₁
      exact not_mem_self_add_q_of_card_le_q hqk haU (hle_q U₁ hU₁) hiU₁ (heq ▸ hiqU₂)
    have hlt := hsep V hV U₂ hU₂ U₁ hU₁ hU_ne.symm
      (part_subset_of_mem_part hk hV hiqV) (part_subset_of_mem_part hk hV hiV)
      (i + (q : ZMod k)) hiqU₂ i hiU₁
    have hval : ((i + (q : ZMod k)) - i).val = q := by
      simp [ZMod.val_natCast_of_lt (by omega : q < k)]
    omega
  rw [qChordedCycleVec_dotProduct hq2 hqk hk hq0, Finset.sum_sub_distrib,
    sum_partitionVec_cycleEdge_eq_sub_card_parts hk hP_ne, hcard, qChordedCycleRHS_def,
    Finset.sum_eq_zero fun i _ ↦ by
      rw [chordEdge_def]; exact (partitionVec_edgePair_eq_zero_iff P _ _ _).mpr (hno_q i),
    sub_zero]

private lemma eq_of_condB {k q : ℕ} [NeZero k] (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (P : Finpartition (Finset.univ : Finset (Fin k)))
    (hB : CycleEqCondB k q hq2 hqk P) :
    qChordedCycleVec k q hq2 hqk ⬝ᵥ partitionVec P = qChordedCycleRHS k q := by
  let hk : 2 ≤ k := by omega
  let hq0 : (q : ZMod k) ≠ 0 := q_ne_zero_zmod hq2 hqk
  let Pcyc := inducedCyclePartition hk P
  rcases hB with ⟨hcard, U₀, hU₀, hU₀_card, hU'_card⟩
  have hP_ne : P ≠ Finpartition.indiscrete Finset.univ_nonempty.ne_empty := by
    rintro rfl
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (card_parts_inducedCyclePartition_indiscrete hk)
    have hs := (inducedCyclePartition hk
      (Finpartition.indiscrete Finset.univ_nonempty.ne_empty)).sum_card_parts
    rw [ha, Finset.sum_singleton] at hs
    have h1 : a.card = k := by simpa [ZMod.card] using hs
    have h2 : a.card = q + 1 := (Finset.mem_singleton.mp (ha ▸ hU₀)) ▸ hU₀_card
    omega
  have hsum_parts_k : ∑ U ∈ Pcyc.parts, U.card = k := by
    rw [Pcyc.sum_card_parts, Finset.card_univ, ZMod.card]
  have hpos : 1 ≤ Pcyc.parts.card := Finset.card_pos.mpr ⟨U₀, hU₀⟩
  obtain ⟨c', hc'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Pcyc.parts.card ≠ 0)
  have hsum_k : (c' + 1) * q + 1 = k := by
    have hs := Finset.add_sum_erase Pcyc.parts (fun U ↦ U.card) hU₀
    have hcon := Finset.sum_congr rfl fun U' (hU' : U' ∈ Pcyc.parts.erase U₀) ↦
      hU'_card U' (Finset.mem_of_mem_erase hU') (Finset.ne_of_mem_erase hU')
    rw [hcon, Finset.sum_const, Finset.card_erase_of_mem hU₀, nsmul_eq_mul, Nat.cast_id,
      hsum_parts_k, hU₀_card, hc', Nat.succ_sub_one] at hs
    linarith
  have hk_gt : 2 * q < k := by
    have hc'_pos : 1 ≤ c' := Nat.pos_of_ne_zero fun hz ↦ by rw [hz] at hsum_k; omega
    nlinarith
  obtain ⟨a₀, ha₀, -, _⟩ := inducedCyclePartition_part_eq_cyclicInterval hk hP_ne hU₀
  have h_uniq_q : ∀ i : ZMod k,
      inSamePart P (zmodFin hk i) (zmodFin hk (i + (q : ZMod k))) ↔ i = a₀ := by
    intro i; constructor
    · intro ⟨V, hV, hiV, hiqV⟩
      let U₁ := Pcyc.part i
      let U₂ := Pcyc.part (i + (q : ZMod k))
      have hU₁ : U₁ ∈ Pcyc.parts := Pcyc.part_mem.mpr (Finset.mem_univ _)
      have hU₂ : U₂ ∈ Pcyc.parts := Pcyc.part_mem.mpr (Finset.mem_univ _)
      have hiU₁ : i ∈ U₁ := Pcyc.mem_part (Finset.mem_univ _)
      have hiqU₂ : i + (q : ZMod k) ∈ U₂ := Pcyc.mem_part (Finset.mem_univ _)
      by_cases hU_eq : U₁ = U₂
      · by_cases hU₁_U₀ : U₁ = U₀
        · obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp (ha₀ ▸ hU₁_U₀ ▸ hiU₁)
          have hlt := cyclicInterval_add_q_lt hqk ha₀ (Or.inr ⟨hU₀_card, hk_gt⟩)
            (Finset.mem_range.mp hr₁) (hU₁_U₀ ▸ hU_eq ▸ hiqU₂)
          simp [(by omega : r₁ = 0)]
        · obtain ⟨a₁, ha₁, -, -⟩ := inducedCyclePartition_part_eq_cyclicInterval hk hP_ne hU₁
          exact False.elim (not_mem_self_add_q_of_card_le_q hqk ha₁
            (hU'_card U₁ hU₁ hU₁_U₀).le hiU₁ (hU_eq ▸ hiqU₂))
      · exfalso
        obtain ⟨-, W, hW, -, -, hWsub⟩ := exists_intermediate_cyclePart hk hP_ne hV
          hU₁ hU₂ hU_eq (part_subset_of_mem_part hk hV hiV)
          (part_subset_of_mem_part hk hV hiqV) (by omega : 1 ≤ q) hiU₁ hiqU₂
        have hWle : W.card ≤ q - 1 := by
          simpa [Nat.card_Ioo] using (Finset.card_le_card hWsub).trans Finset.card_image_le
        by_cases hWU₀ : W = U₀
        · have h1 := hWle; rw [hWU₀, hU₀_card] at h1; omega
        · have h1 := hWle; rw [hU'_card W hW hWU₀] at h1; omega
    · intro hi; rw [hi]
      exact inSamePart_of_reachable hk
        ((exists_mem_inducedCyclePartition_iff hk P a₀ (a₀ + (q : ZMod k))).mp ⟨U₀, hU₀,
          ha₀ ▸ Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩,
          ha₀ ▸ Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr (by omega), rfl⟩⟩)
  rw [qChordedCycleVec_dotProduct hq2 hqk hk hq0, Finset.sum_sub_distrib,
    sum_partitionVec_cycleEdge_eq_sub_card_parts hk hP_ne, hcard, qChordedCycleRHS_def,
    (by simp_rw [chordEdge_def, partitionVec_edgePair, h_uniq_q]; simp :
      (∑ i : ZMod k, partitionVec P (chordEdge hk i (q : ZMod k) hq0)) = 1),
    Nat.cast_sub (ceil_div_bounds hq2 hqk).1, Nat.cast_one]
  ring

private lemma nat_sum_eq_one_exists {α : Type*} {s : Finset α} {f : α → ℕ}
    (hsum : ∑ x ∈ s, f x = 1) :
    ∃ x ∈ s, f x = 1 ∧ ∀ y ∈ s, y ≠ x → f y = 0 := by
  classical
  have hex : ∃ x ∈ s, f x ≠ 0 := by
    by_contra hall; push Not at hall; rw [Finset.sum_eq_zero hall] at hsum; omega
  obtain ⟨x, hx, hx0⟩ := hex
  have hx1 : f x = 1 :=
    le_antisymm (hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx) (Nat.pos_of_ne_zero hx0)
  refine ⟨x, hx, hx1, fun y hy hyx ↦ ?_⟩
  have hadd : f x + f y ≤ 1 := hsum ▸ Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) hx hy hyx.symm
  omega

private lemma card_Ioo_zero_le_sub_one (q : ℕ) : (Finset.Ioo 0 q).card ≤ q - 1 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · have hle := Finset.card_le_card (fun t ht ↦ by
      rw [Finset.mem_Ioo] at ht
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr ht.2⟩ :
      Finset.Ioo 0 q ⊆ (Finset.range q).erase 0)
    rwa [Finset.card_erase_of_mem (Finset.mem_range.mpr hq), Finset.card_range] at hle

private lemma condA_or_condB_of_eq {k q : ℕ} [NeZero k] (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (P : Finpartition (Finset.univ : Finset (Fin k)))
    (heq : qChordedCycleVec k q hq2 hqk ⬝ᵥ partitionVec P = qChordedCycleRHS k q) :
    CycleEqCondA k q hq2 hqk P ∨ CycleEqCondB k q hq2 hqk P := by
  classical
  let hk : 2 ≤ k := by omega
  let hq0 : (q : ZMod k) ≠ 0 := q_ne_zero_zmod hq2 hqk
  let Pcyc := inducedCyclePartition hk P
  let L := Nat.ceil ((k : ℝ) / (q : ℝ))
  have hL_bounds := ceil_div_bounds hq2 hqk
  have hP_ne : P ≠ Finpartition.indiscrete Finset.univ_nonempty.ne_empty := by
    rintro rfl; rw [indiscrete_dotProduct_eq_zero hq2 hqk, qChordedCycleRHS_def] at heq
    have hLlt : (L : ℝ) < (k : ℝ) := by exact_mod_cast hL_bounds.2.2.2
    linarith
  let Qset := Finset.univ.filter fun i : ZMod k ↦
    inSamePart P (zmodFin hk i) (zmodFin hk (i + (q : ZMod k)))
  have hsum_eq : Pcyc.parts.card + Qset.card = L := by
    rw [qChordedCycleVec_dotProduct hq2 hqk hk hq0, Finset.sum_sub_distrib,
      sum_partitionVec_cycleEdge_eq_sub_card_parts hk hP_ne, qChordedCycleRHS_def,
      (by simp_rw [chordEdge_def, partitionVec_edgePair, Finset.sum_boole, Qset] :
        (∑ i : ZMod k, partitionVec P (chordEdge hk i (q : ZMod k) hq0)) = (Qset.card : ℝ))] at heq
    exact_mod_cast (by push_cast; linarith : ((Pcyc.parts.card + Qset.card : ℕ) : ℝ) = (L : ℝ))
  let m : ℕ := ∑ U ∈ Pcyc.parts, (U.card - q)
  have hm_le_Q : m ≤ Qset.card := by
    let fU : Finset (ZMod k) → Finset (ZMod k) :=
      fun U ↦ U.filter fun i : ZMod k ↦ i + (q : ZMod k) ∈ U
    have hsub : Pcyc.parts.biUnion fU ⊆ Qset := fun i hi ↦ by
      obtain ⟨U, hU, hiU⟩ := Finset.mem_biUnion.mp hi; rw [Finset.mem_filter] at hiU ⊢
      obtain ⟨V, ⟨hV, hsubV⟩, _⟩ := inducedCyclePartition_part_subset_unique_part hk P hU
      obtain ⟨a, haV, hax⟩ := Finset.mem_image.mp (hsubV hiU.1)
      obtain ⟨b, hbV, hbx⟩ := Finset.mem_image.mp (hsubV hiU.2)
      exact ⟨Finset.mem_univ _, V, hV, (by rw [← hax, zmodFin_apply_symm]; exact haV),
        (by rw [← hbx, zmodFin_apply_symm]; exact hbV)⟩
    have hdisj : (Pcyc.parts : Set (Finset (ZMod k))).PairwiseDisjoint fU := fun U hU V hV hUV ↦
      Finset.disjoint_left.mpr fun i hiU hiV ↦ Finset.disjoint_left.mp (Pcyc.disjoint hU hV hUV)
        (Finset.mem_filter.mp hiU).1 (Finset.mem_filter.mp hiV).1
    have hsum_le := Finset.sum_le_sum fun U (hU : U ∈ Pcyc.parts) ↦ by
      obtain ⟨a, haU, -, hUk⟩ := inducedCyclePartition_part_eq_cyclicInterval hk hP_ne hU
      exact cyclicInterval_qChord_card_ge hqk haU hUk
    rw [← Finset.card_biUnion hdisj] at hsum_le; exact hsum_le.trans (Finset.card_le_card hsub)
  have hsum_parts_k : ∑ U ∈ Pcyc.parts, U.card = k := by
    rw [Pcyc.sum_card_parts, Finset.card_univ, ZMod.card]
  have hk_le_cq : k ≤ Pcyc.parts.card * q + m := by
    have hsum_le := Finset.sum_le_sum fun U (_ : U ∈ Pcyc.parts) ↦
      (by omega : U.card ≤ q + (U.card - q))
    rwa [hsum_parts_k, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_le
  let d := L - Pcyc.parts.card
  have hc_le_L : Pcyc.parts.card ≤ L := by omega
  have hL_eq : L = Pcyc.parts.card + d := by omega
  have hm_le_d : m ≤ d := by omega
  have hc_pos : 1 ≤ Pcyc.parts.card := by
    by_contra h0; have hc0 : Pcyc.parts.card = 0 := by omega
    rw [hc0, zero_mul] at hk_le_cq; omega
  have hd_lt2 : d < 2 := by
    obtain ⟨c', hc'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Pcyc.parts.card ≠ 0)
    have hlt_k : (L - 1) * q < k := hL_bounds.2.1; rw [hL_eq, hc'] at hlt_k
    have hsub1 : c'.succ + d - 1 = c' + d := by omega
    rw [hsub1] at hlt_k; rw [hc'] at hk_le_cq; nlinarith
  obtain hd0 | hd1 : d = 0 ∨ d = 1 := by omega
  · left
    have hc_eq : Pcyc.parts.card = L := by omega
    have hQ0 : Qset.card = 0 := by omega
    have hm0 : m = 0 := by omega
    have hle_q : ∀ U ∈ Pcyc.parts, U.card ≤ q := fun U hU ↦ by
      have h0 : U.card - q = 0 := Finset.sum_eq_zero_iff.mp hm0 U hU; omega
    refine ⟨hc_eq, hle_q, ?_⟩
    intro V hV U₁ hU₁ U₂ hU₂ hU_ne hsub₁ hsub₂ i hiU₁ j hjU₂
    by_contra hle_d; push Not at hle_d
    let d_ij := (i - j).val
    have hij_eq : i = j + (d_ij : ZMod k) := by dsimp [d_ij]; rw [ZMod.natCast_zmod_val]; ring
    have hd_pos : 0 < d_ij := Nat.pos_of_ne_zero fun hd0' ↦ by
      rw [hd0', Nat.cast_zero, add_zero] at hij_eq
      exact Finset.disjoint_left.mp (Pcyc.disjoint hU₁ hU₂ hU_ne) (hij_eq ▸ hiU₁) hjU₂
    have hjq_not_V : zmodFin hk (j + (q : ZMod k)) ∉ V := fun hjqV ↦ by
      have hjq_mem : j ∈ Qset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨V, hV,
        (by obtain ⟨b, hbV, hbx⟩ := Finset.mem_image.mp (hsub₂ hjU₂)
            rw [← hbx, zmodFin_apply_symm]; exact hbV), hjqV⟩⟩
      have hpos : 0 < Qset.card := Finset.card_pos.mpr ⟨j, hjq_mem⟩
      omega
    have hjq_not_U₁ : j + (q : ZMod k) ∉ U₁ := fun hjqU₁ ↦ by
      obtain ⟨b, hbV, hbx⟩ := Finset.mem_image.mp (hsub₁ hjqU₁)
      exact hjq_not_V (by rw [← hbx, zmodFin_apply_symm]; exact hbV)
    have hd_lt_q : d_ij < q := lt_of_le_of_ne hle_d fun heq_q ↦
      hjq_not_U₁ (by rw [← heq_q, ← hij_eq]; exact hiU₁)
    obtain ⟨_, W, hW, hWU₂, hWU₁, hW_sub0⟩ := exists_intermediate_cyclePart hk hP_ne hV
      hU₂ hU₁ hU_ne.symm hsub₂ hsub₁ (by omega : 1 ≤ d_ij) hjU₂ (hij_eq ▸ hiU₁)
    have h0U₁ : j + ((0 : ℕ) : ZMod k) ∉ U₁ := by
      simpa using Finset.disjoint_left.mp (Pcyc.disjoint hU₂ hU₁ hU_ne.symm) hjU₂
    obtain ⟨a₁, ha₁, -, -⟩ := inducedCyclePartition_part_eq_cyclicInterval hk hP_ne hU₁
    have hU₁_sub := cyclicInterval_subset_Ioo ha₁ (by omega : 0 < d_ij) hd_lt_q
      (hij_eq ▸ hiU₁) h0U₁ hjq_not_U₁
    have hW_sub : W ⊆ (Finset.Ioo 0 q).image (fun t : ℕ ↦ j + (t : ZMod k)) :=
      hW_sub0.trans (Finset.image_subset_image (Finset.Ioo_subset_Ioo_right hd_lt_q.le))
    have hunion_le : U₁.card + W.card ≤ q - 1 := by
      have hunion_eq : (W ∪ U₁).card = W.card + U₁.card :=
        Finset.card_union_of_disjoint (Pcyc.disjoint hW hU₁ hWU₁)
      have hc := ((Finset.card_le_card (Finset.union_subset hW_sub hU₁_sub)).trans
        Finset.card_image_le).trans (card_Ioo_zero_le_sub_one q)
      omega
    have hW_erase : W ∈ Pcyc.parts.erase U₁ := Finset.mem_erase.mpr ⟨hWU₁, hW⟩
    have hsplit : U₁.card + W.card + ∑ U ∈ (Pcyc.parts.erase U₁).erase W, U.card = k := by
      have hs := Finset.add_sum_erase Pcyc.parts (fun U ↦ U.card) hU₁
      have hs2 := Finset.add_sum_erase (Pcyc.parts.erase U₁) (fun U ↦ U.card) hW_erase
      dsimp only [Pcyc] at hs hs2 hsum_parts_k
      rw [← hs2, ← add_assoc] at hs; exact hs.trans hsum_parts_k
    have hrest_le : ∑ U ∈ (Pcyc.parts.erase U₁).erase W, U.card ≤ (Pcyc.parts.card - 2) * q := by
      have hcon := Finset.sum_le_sum fun U (hU : U ∈ (Pcyc.parts.erase U₁).erase W) ↦
        hle_q U (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hU))
      rwa [Finset.sum_const, Finset.card_erase_of_mem hW_erase,
        Finset.card_erase_of_mem hU₁, nsmul_eq_mul] at hcon
    have h2c : 2 ≤ Pcyc.parts.card := Finset.one_lt_card.mpr ⟨W, hW, U₁, hU₁, hWU₁⟩
    have hlt_k : (L - 1) * q < k := hL_bounds.2.1; rw [← hc_eq] at hlt_k
    have hmul : q + (Pcyc.parts.card - 2) * q = (Pcyc.parts.card - 1) * q := by
      have h1 : 1 + (Pcyc.parts.card - 2) = Pcyc.parts.card - 1 := by omega
      calc q + (Pcyc.parts.card - 2) * q = (1 + (Pcyc.parts.card - 2)) * q := by ring
        _ = (Pcyc.parts.card - 1) * q := by rw [h1]
    have hk_le' : k ≤ (Pcyc.parts.card - 1) * q := by
      calc k = U₁.card + W.card + ∑ U ∈ (Pcyc.parts.erase U₁).erase W, U.card := hsplit.symm
        _ ≤ q + (Pcyc.parts.card - 2) * q := by omega
        _ = (Pcyc.parts.card - 1) * q := hmul
    omega
  · right
    have hc_eq : Pcyc.parts.card = L - 1 := by omega
    have hQ1 : Qset.card = 1 := by omega
    have hm1 : m = 1 := (Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega)).resolve_left fun hm0 ↦ by
      have hlt_k : (L - 1) * q < k := hL_bounds.2.1
      rw [hm0, add_zero] at hk_le_cq; rw [← hc_eq] at hlt_k; omega
    obtain ⟨U₀, hU₀, hU₀_sub, hU'_sub⟩ := nat_sum_eq_one_exists hm1
    have hU₀_card : U₀.card = q + 1 := by omega
    have hU'_le : ∀ U' ∈ Pcyc.parts, U' ≠ U₀ → U'.card ≤ q := fun U' hU' hne ↦ by
      have h0 : U'.card - q = 0 := hU'_sub U' hU' hne; omega
    have hrem_zero : ∑ U' ∈ Pcyc.parts.erase U₀, (q - U'.card) = 0 := by
      have hcon := Finset.sum_congr rfl fun U' (hU' : U' ∈ Pcyc.parts.erase U₀) ↦
        Nat.sub_add_cancel (hU'_le U' (Finset.mem_of_mem_erase hU') (Finset.ne_of_mem_erase hU'))
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem hU₀,
        nsmul_eq_mul, Nat.cast_id] at hcon
      have hs := Finset.add_sum_erase Pcyc.parts (fun U ↦ U.card) hU₀
      rw [hsum_parts_k, hU₀_card] at hs
      have hc_pos' : 1 ≤ Pcyc.parts.card := Finset.card_pos.mpr ⟨U₀, hU₀⟩
      have hlt_k' : (Pcyc.parts.card - 1) * q + q < k := by
        have h1 : (L - 1) * q < k := hL_bounds.2.1; rw [← hc_eq] at h1
        have hmul : (Pcyc.parts.card - 1) * q + q = Pcyc.parts.card * q := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hc_pos']
        omega
      omega
    refine ⟨hc_eq, U₀, hU₀, hU₀_card, fun U' hU' hne ↦ ?_⟩
    have hq_sub : q - U'.card = 0 :=
      Finset.sum_eq_zero_iff.mp hrem_zero U' (Finset.mem_erase.mpr ⟨hne, hU'⟩)
    have hle := hU'_le U' hU' hne; omega

/-- Equality characterization for the $q$-chorded $k$-cycle inequality (`lem:part`): for any
$2 \le q$ and $2q \le k$, a partition $P$ of $V_k$ attains $a^\top x^P = k - \lceil k / q \rceil$
if and only if either `CycleEqCondA k q hq2 hqk P` or `CycleEqCondB k q hq2 hqk P` holds. -/
theorem qChordedCycle_eq_iff {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (P : Finpartition (Finset.univ : Finset (Fin k))) :
    qChordedCycleVec k q hq2 hqk ⬝ᵥ partitionVec P = qChordedCycleRHS k q ↔
      CycleEqCondA k q hq2 hqk P ∨ CycleEqCondB k q hq2 hqk P := by
  let _ : NeZero k := ⟨by omega⟩
  exact ⟨condA_or_condB_of_eq hq2 hqk P,
    fun h ↦ h.elim (eq_of_condA hq2 hqk P) (eq_of_condB hq2 hqk P)⟩

end CycleEquality

/-! ### 2. Non-vacuity and benchmark witnesses -/

section Witnesses

private def cycleEqCondAWitness7 : Finpartition (Finset.univ : Finset (Fin 7)) :=
  Finpartition.ofExistsUnique ({{0, 1, 2}, {3, 4, 5}, {6}} : Finset (Finset (Fin 7)))
    (fun _ _ _ _ ↦ Finset.mem_univ _)
    (fun a _ ↦ ⟨if a.val < 3 then {0, 1, 2} else if a.val < 6 then {3, 4, 5} else {6},
      ⟨by fin_cases a <;> decide, by fin_cases a <;> decide⟩, fun y ⟨hy, hay⟩ ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hy
        · fin_cases a <;> revert hay <;> decide
        · rcases Finset.mem_insert.mp hy with rfl | hy
          · fin_cases a <;> revert hay <;> decide
          · rw [Finset.mem_singleton.mp hy] at hay ⊢; fin_cases a <;> revert hay <;> decide⟩)
    (by decide)

private def cycleEqCondBWitness7 : Finpartition (Finset.univ : Finset (Fin 7)) :=
  Finpartition.ofExistsUnique ({{0, 1, 2, 3}, {4, 5, 6}} : Finset (Finset (Fin 7)))
    (fun _ _ _ _ ↦ Finset.mem_univ _)
    (fun a _ ↦ ⟨if a.val < 4 then {0, 1, 2, 3} else {4, 5, 6},
      ⟨by fin_cases a <;> decide, by fin_cases a <;> decide⟩, fun y ⟨hy, hay⟩ ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hy
        · fin_cases a <;> revert hay <;> decide
        · rw [Finset.mem_singleton.mp hy] at hay ⊢; fin_cases a <;> revert hay <;> decide⟩)
    (by decide)

private lemma witness7_reach_step {P : Finpartition (Finset.univ : Finset (Fin 7))} (hk : 2 ≤ 7)
    {V : Finset (Fin 7)} (hV : V ∈ P.parts) {a b : Fin 7} (ha : a ∈ V) (hb : b ∈ V)
    (hab : b = a ∨ (b.val : ZMod 7) = (a.val : ZMod 7) + 1) :
    (cyclePartitionGraph hk P).Reachable (a.val : ZMod 7) (b.val : ZMod 7) := by
  rcases hab with rfl | hab; · exact SimpleGraph.Reachable.refl _
  exact SimpleGraph.Adj.reachable ((cyclePartitionGraph_adj hk P _ _).mpr ⟨Or.inl hab, by
    rw [← zmodFin_symm_apply hk a, ← zmodFin_symm_apply hk b, zmodFin_apply_symm,
      zmodFin_apply_symm]
    exact ⟨V, hV, ha, hb⟩⟩)

private lemma witness7_mem_chain {P : Finpartition (Finset.univ : Finset (Fin 7))} (hk : 2 ≤ 7)
    {V : Finset (Fin 7)} (hV : V ∈ P.parts) (a₀ a₁ a₂ a₃ : Fin 7)
    (h01 : a₁ = a₀ ∨ (a₁.val : ZMod 7) = (a₀.val : ZMod 7) + 1)
    (h12 : a₂ = a₁ ∨ (a₂.val : ZMod 7) = (a₁.val : ZMod 7) + 1)
    (h23 : a₃ = a₂ ∨ (a₃.val : ZMod 7) = (a₂.val : ZMod 7) + 1)
    (ha₀ : a₀ ∈ V := by decide) (ha₁ : a₁ ∈ V := by decide)
    (ha₂ : a₂ ∈ V := by decide) (ha₃ : a₃ ∈ V := by decide)
    (hsub : ∀ a : Fin 7, a ∈ V → a = a₀ ∨ a = a₁ ∨ a = a₂ ∨ a = a₃ := by decide) :
    V.image (zmodFin hk).symm ∈ (inducedCyclePartition hk P).parts := by
  have r01 := witness7_reach_step hk hV ha₀ ha₁ h01
  have r12 := witness7_reach_step hk hV ha₁ ha₂ h12
  have r23 := witness7_reach_step hk hV ha₂ ha₃ h23
  have hp : (inducedCyclePartition hk P).part ((zmodFin hk).symm a₀) =
      V.image (zmodFin hk).symm := by
    ext y; rw [mem_part_inducedCyclePartition_iff]
    exact ⟨fun h ↦ by
        obtain ⟨W, hW, hxW, hyW⟩ := inSamePart_of_reachable hk h
        have ha₀' : zmodFin hk ((zmodFin hk).symm a₀) ∈ V := by
          rw [zmodFin_apply_symm]; exact ha₀
        obtain rfl := P.eq_of_mem_parts hW hV hxW ha₀'
        exact Finset.mem_image.mpr ⟨zmodFin hk y, hyW, zmodFin_symm_apply_self _ _⟩,
      fun hy ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
        have hreach : (cyclePartitionGraph hk P).Reachable (a₀.val : ZMod 7) (a.val : ZMod 7) := by
          rcases hsub a ha with rfl | rfl | rfl | rfl <;>
            first | exact SimpleGraph.Reachable.refl _ | exact r01 | exact r01.trans r12 |
              exact r01.trans (r12.trans r23)
        simpa [zmodFin_symm_apply] using hreach⟩
  exact hp ▸ (inducedCyclePartition hk P).part_mem.mpr (Finset.mem_univ _)

private lemma witness7_parts_eq {P : Finpartition (Finset.univ : Finset (Fin 7))} (hk : 2 ≤ 7)
    (S : Finset (Finset (Fin 7)))
    (hmem : ∀ V ∈ S, V.image (zmodFin hk).symm ∈ (inducedCyclePartition hk P).parts)
    (hcov : ∀ a : Fin 7, ∃ V ∈ S, a ∈ V) :
    (inducedCyclePartition hk P).parts = S.image (Finset.image (zmodFin hk).symm) := by
  ext U; rw [Finset.mem_image]
  refine ⟨fun hU ↦ ?_, fun ⟨V, hV, hVU⟩ ↦ hVU ▸ hmem V hV⟩
  obtain ⟨x, hx⟩ := (inducedCyclePartition hk P).nonempty_of_mem_parts hU
  obtain ⟨V, hV, haV⟩ := hcov (zmodFin hk x)
  exact ⟨V, hV, (inducedCyclePartition hk P).eq_of_mem_parts (hmem V hV) hU
    (Finset.mem_image.mpr ⟨_, haV, zmodFin_symm_apply_self _ _⟩) hx⟩

private lemma witness7A_parts (hk : 2 ≤ 7) :
    (inducedCyclePartition hk cycleEqCondAWitness7).parts =
      ({{0, 1, 2}, {3, 4, 5}, {6}} : Finset (Finset (Fin 7))).image
        (Finset.image (zmodFin hk).symm) := by
  refine witness7_parts_eq hk _ (fun V hV ↦ ?_) (fun a ↦ by fin_cases a <;> decide)
  rcases Finset.mem_insert.mp hV with rfl | hV
  · exact witness7_mem_chain hk (Finset.mem_insert_self _ _) 0 1 2 2
      (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
  · rcases Finset.mem_insert.mp hV with rfl | hV
    · exact witness7_mem_chain hk (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        3 4 5 5 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
    · rw [Finset.mem_singleton.mp hV]
      exact witness7_mem_chain hk (by decide) 6 6 6 6 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)

private lemma witness7B_parts (hk : 2 ≤ 7) :
    (inducedCyclePartition hk cycleEqCondBWitness7).parts =
      ({{0, 1, 2, 3}, {4, 5, 6}} : Finset (Finset (Fin 7))).image
        (Finset.image (zmodFin hk).symm) := by
  refine witness7_parts_eq hk _ (fun V hV ↦ ?_) (fun a ↦ by fin_cases a <;> decide)
  rcases Finset.mem_insert.mp hV with rfl | hV
  · exact witness7_mem_chain hk (Finset.mem_insert_self _ _) 0 1 2 3
      (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
  · rw [Finset.mem_singleton.mp hV]
    exact witness7_mem_chain hk (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      4 5 6 6 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)

/-- Benchmark witness on $K_7$ with $q = 3$: `cycleEqCondAWitness7` satisfies `CycleEqCondA` and
attains equality in the $3$-chorded $7$-cycle inequality, while `cycleEqCondBWitness7` satisfies
`CycleEqCondB` and also attains equality, and `⊥` gives strict inequality. -/
theorem qChordedCycle_witness_seven_three :
    ∃ (P₁ P₂ : Finpartition (Finset.univ : Finset (Fin 7))),
      CycleEqCondA 7 3 (by omega) (by omega) P₁ ∧
      qChordedCycleVec 7 3 (by omega) (by omega) ⬝ᵥ partitionVec P₁ =
        qChordedCycleRHS 7 3 ∧
      CycleEqCondB 7 3 (by omega) (by omega) P₂ ∧
      qChordedCycleVec 7 3 (by omega) (by omega) ⬝ᵥ partitionVec P₂ =
        qChordedCycleRHS 7 3 ∧
      qChordedCycleVec 7 3 (by omega) (by omega) ⬝ᵥ
          partitionVec (⊥ : Finpartition (Finset.univ : Finset (Fin 7))) <
        qChordedCycleRHS 7 3 := by
  let f := (zmodFin (by omega : 2 ≤ 7)).symm
  have hinj : Function.Injective f := f.injective
  have hceil : Nat.ceil (((7 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  have hrhs : qChordedCycleRHS 7 3 = 4 := by rw [qChordedCycleRHS_def, hceil]; norm_num
  have hW_card : ∀ W ∈ ({{0, 1, 2}, {3, 4, 5}, {6}} : Finset (Finset (Fin 7))), W.card ≤ 3 := by
    intro W hW
    rcases Finset.mem_insert.mp hW with rfl | hW
    · decide
    · rcases Finset.mem_insert.mp hW with rfl | hW
      · decide
      · rw [Finset.mem_singleton.mp hW]; decide
  have hA : CycleEqCondA 7 3 (by omega) (by omega) cycleEqCondAWitness7 := by
    rw [cycleEqCondA_def]; dsimp only; rw [witness7A_parts, hceil]
    refine ⟨by rw [Finset.card_image_of_injective _ (Finset.image_injective hinj)]; decide,
      fun U hU ↦ by
        obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hU
        rw [Finset.card_image_of_injective _ hinj]; exact hW_card W hW,
      fun V hV U₁ hU₁ U₂ hU₂ hne hsub₁ hsub₂ _ _ _ _ ↦ by
        obtain ⟨W₁, hW₁, rfl⟩ := Finset.mem_image.mp hU₁
        obtain ⟨W₂, hW₂, rfl⟩ := Finset.mem_image.mp hU₂
        obtain ⟨a₁, ha₁⟩ := cycleEqCondAWitness7.nonempty_of_mem_parts hW₁
        obtain ⟨a₂, ha₂⟩ := cycleEqCondAWitness7.nonempty_of_mem_parts hW₂
        exact False.elim (hne (congrArg (Finset.image f)
          ((cycleEqCondAWitness7.eq_of_mem_parts hW₁ hV ha₁
              ((Finset.image_subset_image_iff hinj).mp hsub₁ ha₁)).trans
            (cycleEqCondAWitness7.eq_of_mem_parts hW₂ hV ha₂
              ((Finset.image_subset_image_iff hinj).mp hsub₂ ha₂)).symm)))⟩
  have hB : CycleEqCondB 7 3 (by omega) (by omega) cycleEqCondBWitness7 := by
    rw [cycleEqCondB_def]; dsimp only; rw [witness7B_parts, hceil]
    refine ⟨by rw [Finset.card_image_of_injective _ (Finset.image_injective hinj)]; decide,
      ({0, 1, 2, 3} : Finset (Fin 7)).image f,
      Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _),
      by rw [Finset.card_image_of_injective _ hinj]; decide, fun U' hU' hne' ↦ by
        obtain ⟨W', hW', rfl⟩ := Finset.mem_image.mp hU'
        rcases Finset.mem_insert.mp hW' with rfl | hW'
        · exact False.elim (hne' rfl)
        · rw [Finset.mem_singleton.mp hW', Finset.card_image_of_injective _ hinj]; decide⟩
  exact ⟨cycleEqCondAWitness7, cycleEqCondBWitness7, hA,
    (qChordedCycle_eq_iff (by omega) (by omega) cycleEqCondAWitness7).mpr (Or.inl hA),
    hB, (qChordedCycle_eq_iff (by omega) (by omega) cycleEqCondBWitness7).mpr (Or.inr hB),
    by rw [partitionVec_bot, dotProduct_zero, hrhs]; norm_num⟩

end Witnesses

end Papers.arxiv_2411_03407
