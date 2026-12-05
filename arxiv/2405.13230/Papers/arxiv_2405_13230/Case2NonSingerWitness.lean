module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Maarten De Boeck, Francesco
   Pavese, Andrea Švob, "q-Analogs of divisible design graphs and Deza graphs",
   arXiv:2405.13230, https://arxiv.org/abs/2405.13230v3, DOI:
   https://doi.org/10.1016/j.jcta.2025.106047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13230.Case2GoodLines

import Mathlib.Tactic.FinCases

/-!
# Explicit Non-Singer $2$-Regular $(6, 2)$ Witness for `(23, 9, 14)`

In `main.tex:683`, the paper states: *"Some computations performed with Magma show that the
previous mentioned couples $\{(\mathcal{S}_{H'}, \mathcal{E}_{H'}),
(\mathcal{S}_{H''}, \mathcal{E}_{H''})\}$ have at most $20$ good lines and in case of equality
the $20$ good lines together with $\mathcal{E}_H \cup \mathcal{E}_{H'} \cup \mathcal{E}_{H''}$
give rise to a line-set projectively equivalent to Example~\ref{ex:singer}."*

Whereas the maximum number of good lines is indeed $20$, the triple `(m1, m2, t2) = (23, 9, 14)`
also attains `20` good lines whose union `e23Lines` with the three hyperplane line sets forms a
genuine $2$-regular subspace graph (`IsRegular e23Lines 2`) containing the three hyperplane
configurations and `20` good lines, yet is neither a $(6, 2, 1, 0; 2)$ $q$-Deza graph nor
projectively equivalent to `singerDezaGraph1` (`witness_nonSinger_twenty_goodLines`). This occurs
because Magma's filtering of the 8 equality cases additionally imposes the $q$-Deza common-neighbor
bound $\le 1$. Note that this is a minor omission of the implicit $q$-Deza condition in that
sentence (already present in the proposition's hypotheses), so Proposition `main.tex:675–677`
itself remains true.
-/

public section

namespace Papers.arxiv_2405_13230

open PaperLib.SubspaceGraph

section NonSingerWitness

/-- The $63$ canonical line pairs of `e23Lines` for the triple `(23, 9, 14)`. -/
@[expose] def e23Pairs : List (Fin 64 × Fin 64) :=
  [(1, 2), (1, 16), (1, 18), (2, 4), (2, 5), (3, 40), (3, 41), (4, 8), (4, 10), (5, 33),
   (5, 35), (6, 57), (6, 59), (7, 48), (7, 50), (8, 16), (8, 20), (9, 16), (9, 32), (9, 48),
   (10, 35), (10, 39), (11, 22), (11, 37), (11, 51), (12, 19), (12, 23), (13, 19), (13, 34),
   (13, 49), (14, 48), (14, 52), (15, 21), (15, 35), (15, 54), (17, 44), (17, 45), (18, 38),
   (18, 39), (20, 34), (20, 42), (21, 32), (21, 47), (22, 37), (22, 46), (23, 38), (23, 42),
   (24, 39), (24, 47), (25, 34), (25, 43), (26, 36), (26, 43), (27, 33), (27, 45), (28, 32),
   (28, 40), (29, 37), (29, 46), (30, 33), (30, 44), (31, 36), (31, 40)]

/-- Witness neighbor pairs `(b1, b2)` generating the $3$-dimensional closed neighborhood plane of
each point `k : Fin 64` (`k ≠ 0`) in `e23Lines`. -/
private def e23BasisPairs : Array (Fin 64 × Fin 64) := #[
  (0, 0), (2, 16), (1, 4), (1, 40), (2, 8), (2, 33), (2, 57), (2, 48),
  (4, 16), (16, 32), (4, 35), (22, 37), (4, 19), (19, 34), (4, 48), (21, 35),
  (1, 8), (1, 44), (1, 38), (1, 12), (8, 34), (15, 32), (11, 37), (12, 38),
  (8, 39), (9, 34), (15, 36), (12, 33), (8, 32), (11, 37), (13, 33), (12, 36),
  (9, 21), (5, 27), (13, 20), (5, 10), (5, 26), (11, 22), (5, 18), (10, 18),
  (3, 28), (3, 9), (3, 20), (3, 25), (15, 17), (10, 17), (11, 22), (13, 21),
  (7, 9), (13, 23), (7, 25), (11, 22), (14, 18), (7, 18), (15, 20), (7, 24),
  (11, 22), (6, 9), (14, 21), (6, 25), (13, 17), (6, 17), (14, 20), (6, 24)]

/-- The explicit $63$-line configuration `E₂₃` for `(23, 9, 14)`. -/
def e23Lines : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2)) :=
  badex6Lines ∪ mappedBadexLines 23 0 phi1Sub ∪ mappedBadexLines 9 14 phi2Sub ∪
    goodLinesSet 23 9 14

lemma e23Lines_def :
    e23Lines = badex6Lines ∪ mappedBadexLines 23 0 phi1Sub ∪ mappedBadexLines 9 14 phi2Sub ∪
      goodLinesSet 23 9 14 := by
  unfold e23Lines; rfl

private lemma check_e23_partition :
    (badex6Pairs ++ mappedPairs 23 0 phi1BitMat ++ mappedPairs 9 14 phi2BitMat ++
      goodPairsList 23 9 14).all (fun pr ↦
        pr.1 != 0 && pr.2 != 0 && pr.1 != pr.2 && canonPair pr.1 pr.2 ∈ e23Pairs) = true ∧
    e23Pairs.all (fun pr ↦
      pr.1 != 0 && pr.2 != 0 && pr.1 < pr.2 && pr.2 < bitAdd6 pr.1 pr.2 &&
      (badex6Pairs ++ mappedPairs 23 0 phi1BitMat ++ mappedPairs 9 14 phi2BitMat ++
        goodPairsList 23 9 14).any (fun q ↦ canonPair q.1 q.2 == pr)) = true := by decide

private lemma check_e23_nhd_basis :
    (List.finRange 64).all (fun k ↦
      k == 0 || (
        let bp := e23BasisPairs[k.1]!
        let spanPts : List (Fin 64) :=
          [k, bp.1, bp.2, bitAdd6 k bp.1, bitAdd6 k bp.2,
           bitAdd6 bp.1 bp.2, bitAdd6 k (bitAdd6 bp.1 bp.2)]
        bp.1 != 0 && bp.2 != 0 && k != bp.1 && k != bp.2 && bp.1 != bp.2 &&
        bitAdd6 bp.1 bp.2 != k &&
        spanPts.all (fun x ↦ x != 0) &&
        (e23Pairs.all fun pr ↦
          let hasK := pr.1 == k || pr.2 == k || bitAdd6 pr.1 pr.2 == k
          let allIn := (pr.1 ∈ spanPts) && (pr.2 ∈ spanPts) && (bitAdd6 pr.1 pr.2 ∈ spanPts)
          !hasK || allIn) &&
        ([ (bp.1, bitAdd6 k bp.1), (bp.2, bitAdd6 k bp.2),
          (bitAdd6 bp.1 bp.2, bitAdd6 k (bitAdd6 bp.1 bp.2)) ].all fun xy ↦
            e23Pairs.any fun pr ↦
              (pr.1 == k || pr.2 == k || bitAdd6 pr.1 pr.2 == k) &&
              (pr.1 == xy.1 || pr.2 == xy.1 || bitAdd6 pr.1 pr.2 == xy.1)))) = true := by
  decide

private lemma mem_mappedPairs {m : Fin 96} {t : Fin 16} {phi : BitMat56}
    {pr : Fin 32 × Fin 32} (hpr : pr ∈ badex5Pairs) :
    (phi.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul pr.1)),
     phi.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul pr.2))) ∈ mappedPairs m t phi :=
  List.mem_map_of_mem hpr

private lemma map_line5_e23_phi1 (pr5 : Fin 32 × Fin 32) :
    ((line5OfBits pr5.1 pr5.2).map (rowEquiv (m96GL 23 * t16GL 0)).toLinearMap).map phi1Sub =
      line6OfBits
        (phi1BitMat.vecMul ((t16Bit 0).vecMul ((m96Bit 23).vecMul pr5.1)))
        (phi1BitMat.vecMul ((t16Bit 0).vecMul ((m96Bit 23).vecMul pr5.2))) := by
  have hmap : (k : Fin 32) →
      phi1Sub (rowEquiv (m96GL 23 * t16GL 0) (vec5Equiv.symm k)) =
        vec6Equiv.symm (phi1BitMat.vecMul ((t16Bit 0).vecMul ((m96Bit 23).vecMul k))) := fun k ↦ by
    apply vec6Equiv.injective
    rw [vec6Equiv_phi1Sub, rowEquiv_mul, vec5Equiv_rowEquiv_bit _ _ (matrix5ToBit_t16GL 0),
      vec5Equiv_rowEquiv_bit _ _ (matrix5ToBit_m96GL 23), vec5Equiv.apply_symm_apply,
      vec6Equiv.apply_symm_apply]
  rw [← Submodule.map_comp, line5OfBits_def, line6OfBits_def, Submodule.map_span,
    Set.image_insert_eq, Set.image_singleton, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, hmap pr5.1, hmap pr5.2]

private lemma map_line5_e23_phi2 (pr5 : Fin 32 × Fin 32) :
    ((line5OfBits pr5.1 pr5.2).map (rowEquiv (m96GL 9 * t16GL 14)).toLinearMap).map phi2Sub =
      line6OfBits
        (phi2BitMat.vecMul ((t16Bit 14).vecMul ((m96Bit 9).vecMul pr5.1)))
        (phi2BitMat.vecMul ((t16Bit 14).vecMul ((m96Bit 9).vecMul pr5.2))) := by
  have hmap : (k : Fin 32) →
      phi2Sub (rowEquiv (m96GL 9 * t16GL 14) (vec5Equiv.symm k)) =
        vec6Equiv.symm (phi2BitMat.vecMul ((t16Bit 14).vecMul ((m96Bit 9).vecMul k))) := fun k ↦ by
    apply vec6Equiv.injective
    rw [vec6Equiv_phi2Sub, rowEquiv_mul, vec5Equiv_rowEquiv_bit _ _ (matrix5ToBit_t16GL 14),
      vec5Equiv_rowEquiv_bit _ _ (matrix5ToBit_m96GL 9), vec5Equiv.apply_symm_apply,
      vec6Equiv.apply_symm_apply]
  rw [← Submodule.map_comp, line5OfBits_def, line6OfBits_def, Submodule.map_span,
    Set.image_insert_eq, Set.image_singleton, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, hmap pr5.1, hmap pr5.2]

private lemma e23Lines_eq_e23Pairs :
    e23Lines = (fun pr : Fin 64 × Fin 64 ↦ line6OfBits pr.1 pr.2) '' {pr | pr ∈ e23Pairs} := by
  have ⟨hL, hR⟩ := check_e23_partition
  have h1 : ∀ (pr : Fin 64 × Fin 64),
      pr ∈ badex6Pairs ++ mappedPairs 23 0 phi1BitMat ++ mappedPairs 9 14 phi2BitMat ++
        goodPairsList 23 9 14 →
      line6OfBits pr.1 pr.2 ∈
        (fun q : Fin 64 × Fin 64 ↦ line6OfBits q.1 q.2) '' {q | q ∈ e23Pairs} := by
    intro pr hpr
    have hd := List.all_eq_true.mp hL pr hpr
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hd
    refine ⟨canonPair pr.1 pr.2, hd.2, line6OfBits_eq_canonPair hd.1.1.1 hd.1.1.2 hd.1.2⟩
  ext e
  constructor
  · intro he
    rw [e23Lines_def] at he
    rcases he with ((h0 | h1') | h2) | hg
    · rw [badex6Lines_eq_badex6Pairs] at h0
      obtain ⟨pr, hpr, rfl⟩ := h0
      exact h1 pr (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
        (List.mem_append.mpr (Or.inl hpr))))))
    · rw [mappedBadexLines_def, badexLines_eq_badex5Pairs] at h1'
      obtain ⟨_, ⟨_, ⟨pr5, hpr5, rfl⟩, rfl⟩, rfl⟩ := h1'
      rw [map_line5_e23_phi1]
      exact h1 (phi1BitMat.vecMul ((t16Bit 0).vecMul ((m96Bit 23).vecMul pr5.1)),
          phi1BitMat.vecMul ((t16Bit 0).vecMul ((m96Bit 23).vecMul pr5.2)))
        (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
          (List.mem_append.mpr (Or.inr
            (mem_mappedPairs (m := 23) (t := 0) (phi := phi1BitMat) hpr5)))))))
    · rw [mappedBadexLines_def, badexLines_eq_badex5Pairs] at h2
      obtain ⟨_, ⟨_, ⟨pr5, hpr5, rfl⟩, rfl⟩, rfl⟩ := h2
      rw [map_line5_e23_phi2]
      exact h1 (phi2BitMat.vecMul ((t16Bit 14).vecMul ((m96Bit 9).vecMul pr5.1)),
          phi2BitMat.vecMul ((t16Bit 14).vecMul ((m96Bit 9).vecMul pr5.2)))
        (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
          (mem_mappedPairs (m := 9) (t := 14) (phi := phi2BitMat) hpr5)))))
    · rw [goodLinesSet_def] at hg
      obtain ⟨pr, hpr, rfl⟩ := hg
      exact h1 pr (List.mem_append.mpr (Or.inr hpr))
  · rintro ⟨pr, hpr, rfl⟩
    have hd := List.all_eq_true.mp hR pr hpr
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, List.any_eq_true,
      beq_iff_eq] at hd
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, q, hq_mem, hq_canon⟩ := hd
    have hq_d := List.all_eq_true.mp hL q hq_mem
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hq_d
    have hline_eq : line6OfBits pr.1 pr.2 = line6OfBits q.1 q.2 := by
      rw [← hq_canon]; exact line6OfBits_eq_canonPair hq_d.1.1.1 hq_d.1.1.2 hq_d.1.2
    change line6OfBits pr.1 pr.2 ∈ e23Lines
    rw [hline_eq, e23Lines_def]
    simp only [List.mem_append] at hq_mem
    rcases hq_mem with ((hq0 | hq1) | hq2) | hqg
    · left; left; left; rw [badex6Lines_eq_badex6Pairs]; exact ⟨q, hq0, rfl⟩
    · left; left; right
      change q ∈ badex5Pairs.map _ at hq1
      rw [List.mem_map] at hq1
      obtain ⟨pr5, hpr5, rfl⟩ := hq1
      exact mappedPairs_subset_mappedBadexLines vec6Equiv_phi1Sub
        (List.mem_map.mpr ⟨pr5, hpr5, rfl⟩)
    · left; right
      change q ∈ badex5Pairs.map _ at hq2
      rw [List.mem_map] at hq2
      obtain ⟨pr5, hpr5, rfl⟩ := hq2
      exact mappedPairs_subset_mappedBadexLines vec6Equiv_phi2Sub
        (List.mem_map.mpr ⟨pr5, hpr5, rfl⟩)
    · right; rw [goodLinesSet_def]; exact ⟨q, hqg, rfl⟩

private lemma isSubspaceGraph_e23Lines : IsSubspaceGraph e23Lines := by
  refine isSubspaceGraph_iff.mpr ?_
  intro e he
  rw [e23Lines_eq_e23Pairs] at he
  obtain ⟨pr, hpr, rfl⟩ := he
  have hd := List.all_eq_true.mp check_e23_partition.2 pr hpr
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hd
  exact finrank_line6OfBits hd.1.1.1.1 hd.1.1.1.2 (ne_of_lt hd.1.1.2)

private lemma isRegular_e23Lines : IsRegular e23Lines 2 := by
  refine isRegular_iff.mpr ⟨isSubspaceGraph_e23Lines, fun X ↦ ?_⟩
  obtain ⟨w, hw0, hw_span⟩ := exists_span_singleton_eq X
  let k := vec6Equiv w
  have hk0 : k ≠ 0 := fun h ↦ hw0 ((vec6Equiv_eq_zero_iff w).mp h)
  have hX_eq : X = lineVertex (ZMod 2) (symm_bit6_ne_zero hk0) := by
    apply Subtype.ext; rw [← hw_span, coe_lineVertex, vec6Equiv.symm_apply_apply]
  have hd := List.all_eq_true.mp check_e23_nhd_basis k (List.mem_finRange _)
  have hk0b : (k == 0) = false := beq_false_of_ne hk0
  rw [hk0b, Bool.false_or] at hd
  dsimp only at hd
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at hd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb1, hb2⟩, _⟩, _⟩, _⟩, _⟩, hsp_nz⟩, hall1⟩, hall2⟩ := hd
  let bp := e23BasisPairs[k.1]!
  let P := Submodule.span (ZMod 2)
    {vec6Equiv.symm k, vec6Equiv.symm bp.1, vec6Equiv.symm bp.2}
  have hlin : LinearIndependent (ZMod 2)
      ![vec6Equiv.symm k, vec6Equiv.symm bp.1, vec6Equiv.symm bp.2] := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum i
    have hsum' : c 0 • vec6Equiv.symm k + c 1 • vec6Equiv.symm bp.1 +
        c 2 • vec6Equiv.symm bp.2 = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hsum
    have hbit := congrArg vec6Equiv hsum'
    rw [vec6Equiv_zero] at hbit
    have hnot : ∀ a b d : ZMod 2, a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0 →
        vec6Equiv (a • vec6Equiv.symm k + b • vec6Equiv.symm bp.1 +
          d • vec6Equiv.symm bp.2) ≠ 0 := by
      intro a b d hab
      have hmem_nz : ∀ x : Fin 64,
          x ∈ [k, bp.1, bp.2, bitAdd6 k bp.1, bitAdd6 k bp.2,
            bitAdd6 bp.1 bp.2, bitAdd6 k (bitAdd6 bp.1 bp.2)] → x ≠ 0 := fun x hx ↦ by
        exact hsp_nz x hx
      rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
        rcases zmod_two_eq_zero_or_one d with rfl | rfl
      · simp at hab
      · simpa [vec6Equiv.apply_symm_apply] using hb2
      · simpa [vec6Equiv.apply_symm_apply] using hb1
      · simpa [vec6Equiv_add, vec6Equiv.apply_symm_apply] using
          hmem_nz (bitAdd6 bp.1 bp.2) (by simp)
      · simpa [vec6Equiv.apply_symm_apply] using hk0
      · simpa [vec6Equiv_add, vec6Equiv.apply_symm_apply] using
          hmem_nz (bitAdd6 k bp.2) (by simp)
      · simpa [vec6Equiv_add, vec6Equiv.apply_symm_apply] using
          hmem_nz (bitAdd6 k bp.1) (by simp)
      · have htmp : vec6Equiv ((1 : ZMod 2) • vec6Equiv.symm k +
            (1 : ZMod 2) • vec6Equiv.symm bp.1 + (1 : ZMod 2) • vec6Equiv.symm bp.2) =
            bitAdd6 k (bitAdd6 bp.1 bp.2) := by
          simp [vec6Equiv_add, vec6Equiv.apply_symm_apply, add_assoc]
        exact htmp ▸ hmem_nz (bitAdd6 k (bitAdd6 bp.1 bp.2)) (by simp)
    have h012 : ¬ (c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0) := fun h ↦ hnot (c 0) (c 1) (c 2) h hbit
    push Not at h012
    fin_cases i
    exacts [h012.1, h012.2.1, h012.2.2]
  have hsr : Set.range ![vec6Equiv.symm k, vec6Equiv.symm bp.1, vec6Equiv.symm bp.2] =
      {vec6Equiv.symm k, vec6Equiv.symm bp.1, vec6Equiv.symm bp.2} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
    constructor
    · rintro (h | h | h | ⟨i, _⟩)
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h), Fin.elim0 i]
    · rintro (h | h | h)
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
  have hP_dim : Module.finrank (ZMod 2) P = 3 := by
    change Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      {vec6Equiv.symm k, vec6Equiv.symm bp.1, vec6Equiv.symm bp.2}) = 3
    rw [← hsr, finrank_span_eq_card hlin, Fintype.card_fin]
  refine ⟨P, hP_dim, fun Y ↦ ?_⟩
  obtain ⟨u, hu0, hu_span⟩ := exists_span_singleton_eq Y
  let m := vec6Equiv u
  have hm0 : m ≠ 0 := fun h ↦ hu0 ((vec6Equiv_eq_zero_iff u).mp h)
  have hY_eq : Y = lineVertex (ZMod 2) (symm_bit6_ne_zero hm0) := by
    apply Subtype.ext; rw [← hu_span, coe_lineVertex, vec6Equiv.symm_apply_apply]
  have hP_mem_iff : Y.1 ≤ P ↔
      m ∈ [k, bp.1, bp.2, bitAdd6 k bp.1, bitAdd6 k bp.2,
        bitAdd6 bp.1 bp.2, bitAdd6 k (bitAdd6 bp.1 bp.2)] := by
    rw [hY_eq, coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff]
    change vec6Equiv.symm m ∈ Submodule.span (ZMod 2)
      {vec6Equiv.symm k, vec6Equiv.symm bp.1, vec6Equiv.symm bp.2} ↔ _
    rw [Submodule.mem_span_insert]
    constructor
    · rintro ⟨a, v, hv, hmv⟩
      rw [mem_span_pair_zmod_two] at hv
      have hsub : vec6Equiv.symm m = a • vec6Equiv.symm k + v := hmv
      rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
        rcases hv with rfl | rfl | rfl | rfl
      · exfalso; simp only [zero_smul, zero_add] at hsub; exact symm_bit6_ne_zero hm0 hsub
      · have h1 := congrArg vec6Equiv hsub
        simp [vec6Equiv.apply_symm_apply] at h1; simp [h1]
      · have h1 := congrArg vec6Equiv hsub
        simp [vec6Equiv.apply_symm_apply] at h1; simp [h1]
      · have h1 := congrArg vec6Equiv hsub
        simp [vec6Equiv_add, vec6Equiv.apply_symm_apply] at h1; simp [h1]
      · have h1 := congrArg vec6Equiv hsub
        simp [vec6Equiv.apply_symm_apply] at h1; simp [h1]
      · have h1 := congrArg vec6Equiv hsub
        simp [vec6Equiv_add, vec6Equiv.apply_symm_apply] at h1; simp [h1]
      · have h1 := congrArg vec6Equiv hsub
        simp [vec6Equiv_add, vec6Equiv.apply_symm_apply] at h1; simp [h1]
      · have h1 := congrArg vec6Equiv hsub
        simp [vec6Equiv_add, vec6Equiv.apply_symm_apply] at h1; simp [h1]
    · intro hm_mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem
      rcases hm_mem with h | h | h | h | h | h | h
      · exact ⟨1, 0, Submodule.zero_mem _, by rw [h, one_smul, add_zero]⟩
      · exact ⟨0, vec6Equiv.symm bp.1, Submodule.subset_span (Set.mem_insert _ _),
          by rw [h, zero_smul, zero_add]⟩
      · exact ⟨0, vec6Equiv.symm bp.2,
          Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
          by rw [h, zero_smul, zero_add]⟩
      · exact ⟨1, vec6Equiv.symm bp.1, Submodule.subset_span (Set.mem_insert _ _),
          by rw [h, one_smul, vec6_add_symm]⟩
      · exact ⟨1, vec6Equiv.symm bp.2,
          Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
          by rw [h, one_smul, vec6_add_symm]⟩
      · exact ⟨0, vec6Equiv.symm bp.1 + vec6Equiv.symm bp.2,
          Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
            (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))),
          by rw [h, zero_smul, zero_add, vec6_add_symm]⟩
      · exact ⟨1, vec6Equiv.symm bp.1 + vec6Equiv.symm bp.2,
          Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
            (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))),
          by rw [h, one_smul, vec6_add_symm, vec6_add_symm]⟩
  rw [mem_closedNhd_iff, hP_mem_iff]
  constructor
  · rintro (rfl | hadj)
    · rw [hY_eq] at hX_eq
      have hmk := congrArg vec6Equiv ((lineVertex_eq_iff_zmod_two _ _).mp hX_eq.symm)
      rw [vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply] at hmk
      simp [hmk]
    · have he_mem := hadj.sup_mem
      rw [e23Lines_eq_e23Pairs] at he_mem
      obtain ⟨pr, hpr, hpr_eq⟩ := he_mem
      dsimp only at hpr_eq
      have hpr_all := hall1 pr hpr
      have hk_in : bitInLine6 k pr = true := by
        have hk_sub : vec6Equiv.symm k ∈ line6OfBits pr.1 pr.2 := by
          rw [hpr_eq]
          exact Submodule.mem_sup_left (hX_eq ▸ coe_lineVertex (K := ZMod 2)
            (symm_bit6_ne_zero hk0) ▸ Submodule.mem_span_singleton_self _)
        rw [mem_line6OfBits_iff, vec6Equiv.apply_symm_apply] at hk_sub
        exact hk_sub.resolve_left hk0
      have hm_in : bitInLine6 m pr = true := by
        have hm_sub : vec6Equiv.symm m ∈ line6OfBits pr.1 pr.2 := by
          rw [hpr_eq]
          exact Submodule.mem_sup_right (hY_eq ▸ coe_lineVertex (K := ZMod 2)
            (symm_bit6_ne_zero hm0) ▸ Submodule.mem_span_singleton_self _)
        rw [mem_line6OfBits_iff, vec6Equiv.apply_symm_apply] at hm_sub
        exact hm_sub.resolve_left hm0
      have hpk_cond : (pr.1 == k || pr.2 == k || bitAdd6 pr.1 pr.2 == k) = true := by
        rw [bitInLine6_eq, Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq,
          beq_iff_eq] at hk_in
        rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq]
        rcases hk_in with (h | h) | h <;> rw [h] <;> simp
      have hallIn := hpr_all.resolve_left (fun hc ↦ Bool.noConfusion (hc ▸ hpk_cond))
      rw [bitInLine6_eq] at hm_in
      simp only [Bool.or_eq_true, beq_iff_eq] at hm_in
      rcases hm_in with (h | h) | h
      · rw [h]; exact hallIn.1.1
      · rw [h]; exact hallIn.1.2
      · rw [h]; exact hallIn.2
  · intro hm_mem
    by_cases hmk : m = k
    · left; rw [hX_eq, hY_eq]; exact Subtype.ext (by simp [hmk])
    · right
      have hXY_ne : X ≠ Y := fun h ↦ hmk (by
        rw [hX_eq, hY_eq, lineVertex_eq_iff_zmod_two] at h
        have h' := congrArg vec6Equiv h
        rw [vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply] at h'
        exact h'.symm)
      have hk_line : ∀ xy ∈ ([(bp.1, bitAdd6 k bp.1), (bp.2, bitAdd6 k bp.2),
          (bitAdd6 bp.1 bp.2, bitAdd6 k (bitAdd6 bp.1 bp.2))] : List (Fin 64 × Fin 64)),
          m = xy.1 ∨ m = xy.2 → Adj e23Lines X Y := by
        intro xy hxy hmxy
        obtain ⟨pr, hpr, hcond⟩ := List.any_eq_true.mp (hall2 xy hxy)
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
        have he_mem : line6OfBits pr.1 pr.2 ∈ e23Lines := by
          rw [e23Lines_eq_e23Pairs]; exact ⟨pr, hpr, rfl⟩
        have he2 := isSubspaceGraph_e23Lines.finrank_eq he_mem
        have : FiniteDimensional (ZMod 2) (line6OfBits pr.1 pr.2) :=
          Module.finite_of_finrank_pos (by omega)
        have hk_le : X.1 ≤ line6OfBits pr.1 pr.2 := by
          rw [hX_eq, lineVertex_le_iff_mem]
          exact mem_line6OfBits_of_bitInLine6 (by simpa [or_assoc, eq_comm] using hcond.1)
        have hxy1_le : vec6Equiv.symm xy.1 ∈ line6OfBits pr.1 pr.2 :=
          mem_line6OfBits_of_bitInLine6 (by simpa [or_assoc, eq_comm] using hcond.2)
        have hxy2_le : vec6Equiv.symm xy.2 ∈ line6OfBits pr.1 pr.2 := by
          have hadd : xy.2 = bitAdd6 k xy.1 := by
            rcases List.mem_cons.mp hxy with rfl | hxy
            · rfl
            rcases List.mem_cons.mp hxy with rfl | hxy
            · rfl
            · rw [List.mem_singleton] at hxy; subst hxy; rfl
          rw [hadd, vec6_add_symm]
          exact (line6OfBits pr.1 pr.2).add_mem
            (mem_line6OfBits_of_bitInLine6 (by simpa [or_assoc, eq_comm] using hcond.1)) hxy1_le
        have hm_le : Y.1 ≤ line6OfBits pr.1 pr.2 := by
          rw [hY_eq, lineVertex_le_iff_mem]
          rcases hmxy with h | h <;> rw [h] <;> assumption
        have hsp : X.1 ⊔ Y.1 = line6OfBits pr.1 pr.2 :=
          Submodule.eq_of_le_of_finrank_eq (sup_le hk_le hm_le)
            ((finrank_sup_vertex hXY_ne).trans he2.symm)
        exact adj_iff.mpr ⟨hXY_ne, hsp ▸ he_mem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem
      rcases hm_mem with h | h | h | h | h | h | h
      · exact absurd h hmk
      · exact hk_line (bp.1, bitAdd6 k bp.1) (by simp) (Or.inl h)
      · exact hk_line (bp.2, bitAdd6 k bp.2) (by simp) (Or.inl h)
      · exact hk_line (bp.1, bitAdd6 k bp.1) (by simp) (Or.inr h)
      · exact hk_line (bp.2, bitAdd6 k bp.2) (by simp) (Or.inr h)
      · exact hk_line (bitAdd6 bp.1 bp.2, bitAdd6 k (bitAdd6 bp.1 bp.2)) (by simp) (Or.inl h)
      · exact hk_line (bitAdd6 bp.1 bp.2, bitAdd6 k (bitAdd6 bp.1 bp.2)) (by simp) (Or.inr h)

private lemma check_e23_hyperplane_sections :
    (e23Pairs.all (fun pr ↦
      !(dotZeroBit6 32 pr.1 && dotZeroBit6 32 pr.2) ||
        badex6Pairs.any (fun q ↦ canonPair q.1 q.2 == pr))) = true ∧
    (e23Pairs.all (fun pr ↦
      !(dotZeroBit6 27 pr.1 && dotZeroBit6 27 pr.2) ||
        (mappedPairs 23 0 phi1BitMat).any (fun q ↦ canonPair q.1 q.2 == pr))) = true ∧
    (e23Pairs.all (fun pr ↦
      !(dotZeroBit6 59 pr.1 && dotZeroBit6 59 pr.2) ||
        (mappedPairs 9 14 phi2BitMat).any (fun q ↦ canonPair q.1 q.2 == pr))) = true ∧
    (goodPairsList 23 9 14).Nodup ∧
    (goodPairsList 23 9 14).length = 20 ∧
    (goodPairsList 23 9 14).all (fun pr ↦
      pr.1 != 0 && pr.2 != 0 && pr.1 != pr.2 &&
      dotZeroBit6 32 pr.1 && !dotZeroBit6 27 pr.1 &&
      !dotZeroBit6 32 pr.2 && dotZeroBit6 27 pr.2) = true := by
  decide

private lemma e23_not_qDeza : ¬ IsQDeza e23Lines 2 1 0 := by
  intro hE
  have hadj_of : ∀ {x y : Fin 64}, (hx : x ≠ 0) → (hy : y ≠ 0) → x ≠ y →
      e23Pairs.any (fun pr ↦
        (x == pr.1 || x == pr.2 || x == bitAdd6 pr.1 pr.2) &&
        (y == pr.1 || y == pr.2 || y == bitAdd6 pr.1 pr.2)) = true →
      Adj e23Lines (lineVertex (ZMod 2) (symm_bit6_ne_zero hx))
        (lineVertex (ZMod 2) (symm_bit6_ne_zero hy)) := fun {x y} hx hy hxy hany ↦ by
    obtain ⟨pr, hpr, hp⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
    have hl : line6OfBits pr.1 pr.2 ∈ e23Lines := by
      rw [e23Lines_eq_e23Pairs]; exact ⟨pr, hpr, rfl⟩
    have he2 := isSubspaceGraph_e23Lines.finrank_eq hl
    have : FiniteDimensional (ZMod 2) (line6OfBits pr.1 pr.2) :=
      Module.finite_of_finrank_pos (by omega)
    have hne : lineVertex (ZMod 2) (symm_bit6_ne_zero hx) ≠
        lineVertex (ZMod 2) (symm_bit6_ne_zero hy) := fun h ↦ hxy (by
      have h' := congrArg vec6Equiv ((lineVertex_eq_iff_zmod_two _ _).mp h)
      rwa [vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply] at h')
    have hsp : (lineVertex (ZMod 2) (symm_bit6_ne_zero hx)).1 ⊔
        (lineVertex (ZMod 2) (symm_bit6_ne_zero hy)).1 = line6OfBits pr.1 pr.2 :=
      Submodule.eq_of_le_of_finrank_eq
        (sup_le ((lineVertex_le_iff_mem _).mpr
            (mem_line6OfBits_of_bitInLine6 (by simpa [or_assoc] using hp.1)))
          ((lineVertex_le_iff_mem _).mpr
            (mem_line6OfBits_of_bitInLine6 (by simpa [or_assoc] using hp.2))))
        ((finrank_sup_vertex hne).trans he2.symm)
    exact adj_iff.mpr ⟨hne, hsp ▸ hl⟩
  let P11 := lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (11 : Fin 64) ≠ 0))
  let P22 := lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (22 : Fin 64) ≠ 0))
  let P29 := lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (29 : Fin 64) ≠ 0))
  let P46 := lineVertex (ZMod 2) (symm_bit6_ne_zero (by decide : (46 : Fin 64) ≠ 0))
  have h_11_29 : Adj e23Lines P11 P29 :=
    hadj_of (by decide) (by decide) (by decide) (by decide)
  have h_22_29 : Adj e23Lines P22 P29 :=
    hadj_of (by decide) (by decide) (by decide) (by decide)
  have h_11_46 : Adj e23Lines P11 P46 :=
    hadj_of (by decide) (by decide) (by decide) (by decide)
  have h_22_46 : Adj e23Lines P22 P46 :=
    hadj_of (by decide) (by decide) (by decide) (by decide)
  have h11_22 : P11 ≠ P22 := fun h ↦ by
    have h' := congrArg vec6Equiv ((lineVertex_eq_iff_zmod_two _ _).mp h)
    revert h'; decide
  have h29_46 : P29 ≠ P46 := fun h ↦ by
    have h' := congrArg vec6Equiv ((lineVertex_eq_iff_zmod_two _ _).mp h)
    revert h'; decide
  have hsub : ({P29, P46} : Set _) ⊆ (simpleGraph e23Lines).commonNeighbors P11 P22 := by
    rintro Z (rfl | rfl)
    · exact ⟨simpleGraph_adj.mpr h_11_29, simpleGraph_adj.mpr h_22_29⟩
    · exact ⟨simpleGraph_adj.mpr h_11_46, simpleGraph_adj.mpr h_22_46⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair h29_46] at hle
  rcases hE.commonNeighbors_eq h11_22 with h0 | h1 <;> omega

/-- Explicit witness refuting the informal Magma uniqueness claim in `main.tex:683` when the
$q$-Deza common-neighbor condition is omitted: the triple `(23, 9, 14)` yields a $2$-regular
subspace graph `e23Lines` of $63$ lines containing all three hyperplane line sets and $20$ good
lines, which is neither `(6, 2, 1, 0; 2)` $q$-Deza nor projectively equivalent to
`singerDezaGraph1`. -/
theorem witness_nonSinger_twenty_goodLines :
    IsRegular e23Lines 2 ∧
    e23Lines.ncard = 63 ∧
    hyperplaneLines e23Lines h0Sub = badex6Lines ∧
    hyperplaneLines e23Lines h1Sub = mappedBadexLines 23 0 phi1Sub ∧
    hyperplaneLines e23Lines h2Sub = mappedBadexLines 9 14 phi2Sub ∧
    (goodLinesSet 23 9 14).ncard = 20 ∧
    ¬ IsQDeza e23Lines 2 1 0 ∧
    ¬ ProjEquiv e23Lines singerDezaGraph1 := by
  have hreg := isRegular_e23Lines
  have h63 : e23Lines.ncard = 63 := by
    have hmul := hreg.mul_ncard_edges_eq
    rw [ZMod.card, Module.finrank_fin_fun] at hmul
    have h2 : qBinom 2 2 1 = 3 := by decide
    have h6 : qBinom 2 6 1 = 63 := by decide
    rw [h2, h6] at hmul; omega
  have hsec := check_e23_hyperplane_sections
  have hH0 : hyperplaneLines e23Lines h0Sub = badex6Lines := by
    ext e
    simp only [mem_hyperplaneLines_iff]
    refine ⟨fun ⟨he, heH⟩ ↦ ?_, fun he ↦ ?_⟩
    · rw [e23Lines_eq_e23Pairs] at he
      obtain ⟨pr, hpr, rfl⟩ := he
      have hd := List.all_eq_true.mp hsec.1 pr hpr
      have hdot : dotZeroBit6 32 pr.1 = true ∧ dotZeroBit6 32 pr.2 = true := ⟨by
        rw [dotZeroBit6_eq_true_iff, ← mem_hyperplane6OfNormal_iff, ← h0Sub_def]
        exact heH (mem_line6OfBits_of_bitInLine6 (Or.inl rfl)), by
        rw [dotZeroBit6_eq_true_iff, ← mem_hyperplane6OfNormal_iff, ← h0Sub_def]
        exact heH (mem_line6OfBits_of_bitInLine6 (Or.inr (Or.inl rfl)))⟩
      rw [hdot.1, hdot.2] at hd
      simp only [Bool.and_self, Bool.not_true, Bool.false_or, List.any_eq_true,
        beq_iff_eq] at hd
      obtain ⟨q, hq_mem, hq_canon⟩ := hd
      have hq_d := List.all_eq_true.mp check_e23_partition.1 q
        (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
          (List.mem_append.mpr (Or.inl hq_mem))))))
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hq_d
      have hline_eq : line6OfBits pr.1 pr.2 = line6OfBits q.1 q.2 := by
        rw [← hq_canon]; exact line6OfBits_eq_canonPair hq_d.1.1.1 hq_d.1.1.2 hq_d.1.2
      change line6OfBits pr.1 pr.2 ∈ badex6Lines
      rw [hline_eq, badex6Lines_eq_badex6Pairs]
      exact ⟨q, hq_mem, rfl⟩
    · refine ⟨by rw [e23Lines_def]; left; left; left; exact he,
        badex6Lines_subset_le_h0Sub he⟩
  have hH1 : hyperplaneLines e23Lines h1Sub = mappedBadexLines 23 0 phi1Sub := by
    ext e
    simp only [mem_hyperplaneLines_iff]
    refine ⟨fun ⟨he, heH⟩ ↦ ?_, fun he ↦ ?_⟩
    · rw [e23Lines_eq_e23Pairs] at he
      obtain ⟨pr, hpr, rfl⟩ := he
      have hd := List.all_eq_true.mp hsec.2.1 pr hpr
      have hdot : dotZeroBit6 27 pr.1 = true ∧ dotZeroBit6 27 pr.2 = true := ⟨by
        rw [dotZeroBit6_eq_true_iff, ← mem_hyperplane6OfNormal_iff, ← h1Sub_def]
        exact heH (mem_line6OfBits_of_bitInLine6 (Or.inl rfl)), by
        rw [dotZeroBit6_eq_true_iff, ← mem_hyperplane6OfNormal_iff, ← h1Sub_def]
        exact heH (mem_line6OfBits_of_bitInLine6 (Or.inr (Or.inl rfl)))⟩
      rw [hdot.1, hdot.2] at hd
      simp only [Bool.and_self, Bool.not_true, Bool.false_or, List.any_eq_true,
        beq_iff_eq] at hd
      obtain ⟨q, hq_mem, hq_canon⟩ := hd
      have hq_d := List.all_eq_true.mp check_e23_partition.1 q
        (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
          (List.mem_append.mpr (Or.inr hq_mem))))))
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hq_d
      have hline_eq : line6OfBits pr.1 pr.2 = line6OfBits q.1 q.2 := by
        rw [← hq_canon]; exact line6OfBits_eq_canonPair hq_d.1.1.1 hq_d.1.1.2 hq_d.1.2
      change line6OfBits pr.1 pr.2 ∈ mappedBadexLines 23 0 phi1Sub
      rw [hline_eq]
      exact mappedPairs_subset_mappedBadexLines vec6Equiv_phi1Sub hq_mem
    · refine ⟨by rw [e23Lines_def]; left; left; right; exact he, ?_⟩
      rw [mappedBadexLines_def] at he
      obtain ⟨e', -, rfl⟩ := he
      rintro _ ⟨v, _, rfl⟩
      exact phi1Sub_mem_h1Sub v
  have hH2 : hyperplaneLines e23Lines h2Sub = mappedBadexLines 9 14 phi2Sub := by
    ext e
    simp only [mem_hyperplaneLines_iff]
    refine ⟨fun ⟨he, heH⟩ ↦ ?_, fun he ↦ ?_⟩
    · rw [e23Lines_eq_e23Pairs] at he
      obtain ⟨pr, hpr, rfl⟩ := he
      have hd := List.all_eq_true.mp hsec.2.2.1 pr hpr
      have hdot : dotZeroBit6 59 pr.1 = true ∧ dotZeroBit6 59 pr.2 = true := ⟨by
        rw [dotZeroBit6_eq_true_iff, ← mem_hyperplane6OfNormal_iff, ← h2Sub_def]
        exact heH (mem_line6OfBits_of_bitInLine6 (Or.inl rfl)), by
        rw [dotZeroBit6_eq_true_iff, ← mem_hyperplane6OfNormal_iff, ← h2Sub_def]
        exact heH (mem_line6OfBits_of_bitInLine6 (Or.inr (Or.inl rfl)))⟩
      rw [hdot.1, hdot.2] at hd
      simp only [Bool.and_self, Bool.not_true, Bool.false_or, List.any_eq_true,
        beq_iff_eq] at hd
      obtain ⟨q, hq_mem, hq_canon⟩ := hd
      have hq_d := List.all_eq_true.mp check_e23_partition.1 q
        (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hq_mem))))
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hq_d
      have hline_eq : line6OfBits pr.1 pr.2 = line6OfBits q.1 q.2 := by
        rw [← hq_canon]; exact line6OfBits_eq_canonPair hq_d.1.1.1 hq_d.1.1.2 hq_d.1.2
      change line6OfBits pr.1 pr.2 ∈ mappedBadexLines 9 14 phi2Sub
      rw [hline_eq]
      exact mappedPairs_subset_mappedBadexLines vec6Equiv_phi2Sub hq_mem
    · refine ⟨by rw [e23Lines_def]; left; right; exact he, ?_⟩
      rw [mappedBadexLines_def] at he
      obtain ⟨e', -, rfl⟩ := he
      rintro _ ⟨v, _, rfl⟩
      exact phi2Sub_mem_h2Sub v
  have hgood20 : (goodLinesSet 23 9 14).ncard = 20 := by
    have hinj : Set.InjOn (fun pr : Fin 64 × Fin 64 ↦ line6OfBits pr.1 pr.2)
        {pr | pr ∈ goodPairsList 23 9 14} := by
      intro p1 hp1 p2 hp2 heq
      have h1 := List.all_eq_true.mp hsec.2.2.2.2.2 p1 hp1
      have h2 := List.all_eq_true.mp hsec.2.2.2.2.2 p2 hp2
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h1 h2
      have hmem1 : vec6Equiv.symm p1.1 ∈ line6OfBits p2.1 p2.2 := by
        dsimp only at heq; rw [← heq, line6OfBits_def]
        exact Submodule.subset_span (Set.mem_insert _ _)
      have hmem2 : vec6Equiv.symm p1.2 ∈ line6OfBits p2.1 p2.2 := by
        dsimp only at heq; rw [← heq, line6OfBits_def]
        exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rw [mem_line6OfBits_iff, vec6Equiv.apply_symm_apply, bitInLine6_eq] at hmem1 hmem2
      simp only [h1.1.1.1.1.1.1, false_or, Bool.or_eq_true, beq_iff_eq] at hmem1
      simp only [h1.1.1.1.1.1.2, false_or, Bool.or_eq_true, beq_iff_eq] at hmem2
      have h1_h0 : vec6Equiv.symm p1.1 ∈ h0Sub := by
        have h' := (dotZeroBit6_eq_true_iff 32 p1.1).mp h1.1.1.1.2
        rwa [← mem_hyperplane6OfNormal_iff, ← h0Sub_def] at h'
      have h1_nh1 : vec6Equiv.symm p1.1 ∉ h1Sub := fun h ↦ by
        rw [h1Sub_def, mem_hyperplane6OfNormal_iff, ← dotZeroBit6_eq_true_iff] at h
        exact Bool.noConfusion (h.symm.trans h1.1.1.2)
      have h1_nh0 : vec6Equiv.symm p1.2 ∉ h0Sub := fun h ↦ by
        rw [h0Sub_def, mem_hyperplane6OfNormal_iff, ← dotZeroBit6_eq_true_iff] at h
        exact Bool.noConfusion (h.symm.trans h1.1.2)
      have h1_h1 : vec6Equiv.symm p1.2 ∈ h1Sub := by
        have h' := (dotZeroBit6_eq_true_iff 27 p1.2).mp h1.2
        rwa [← mem_hyperplane6OfNormal_iff, ← h1Sub_def] at h'
      have h2_h0 : vec6Equiv.symm p2.1 ∈ h0Sub := by
        have h' := (dotZeroBit6_eq_true_iff 32 p2.1).mp h2.1.1.1.2
        rwa [← mem_hyperplane6OfNormal_iff, ← h0Sub_def] at h'
      have h2_nh1 : vec6Equiv.symm p2.1 ∉ h1Sub := fun h ↦ by
        rw [h1Sub_def, mem_hyperplane6OfNormal_iff, ← dotZeroBit6_eq_true_iff] at h
        exact Bool.noConfusion (h.symm.trans h2.1.1.2)
      have h2_nh0 : vec6Equiv.symm p2.2 ∉ h0Sub := fun h ↦ by
        rw [h0Sub_def, mem_hyperplane6OfNormal_iff, ← dotZeroBit6_eq_true_iff] at h
        exact Bool.noConfusion (h.symm.trans h2.1.2)
      have h2_h1 : vec6Equiv.symm p2.2 ∈ h1Sub := by
        have h' := (dotZeroBit6_eq_true_iff 27 p2.2).mp h2.2
        rwa [← mem_hyperplane6OfNormal_iff, ← h1Sub_def] at h'
      have h2_sum_nh0 : vec6Equiv.symm (bitAdd6 p2.1 p2.2) ∉ h0Sub := fun h ↦ h2_nh0 (by
        have hsum : vec6Equiv.symm p2.2 =
            vec6Equiv.symm (bitAdd6 p2.1 p2.2) - vec6Equiv.symm p2.1 := by
          rw [vec6_add_symm]; abel
        rw [hsum]; exact h0Sub.sub_mem h h2_h0)
      have h2_sum_nh1 : vec6Equiv.symm (bitAdd6 p2.1 p2.2) ∉ h1Sub := fun h ↦ h2_nh1 (by
        have hsum : vec6Equiv.symm p2.1 =
            vec6Equiv.symm (bitAdd6 p2.1 p2.2) - vec6Equiv.symm p2.2 := by
          rw [vec6_add_symm]; abel
        rw [hsum]; exact h1Sub.sub_mem h h2_h1)
      have heq1 : p1.1 = p2.1 := by
        rcases hmem1 with (h | h) | h
        · exact h
        · exact absurd (h ▸ h1_h0) h2_nh0
        · exact absurd (h ▸ h1_h0) h2_sum_nh0
      have heq2 : p1.2 = p2.2 := by
        rcases hmem2 with (h | h) | h
        · exact absurd (h ▸ h1_h1) h2_nh1
        · exact h
        · exact absurd (h ▸ h1_h1) h2_sum_nh1
      exact Prod.ext heq1 heq2
    rw [goodLinesSet_def, Set.InjOn.ncard_image hinj]
    have heq : {pr | pr ∈ goodPairsList 23 9 14} =
        ((goodPairsList 23 9 14).toFinset : Set (Fin 64 × Fin 64)) := by
      ext x; simp
    rw [heq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hsec.2.2.2.1, hsec.2.2.2.2.1]
  have hnot_deza : ¬ IsQDeza e23Lines 2 1 0 := e23_not_qDeza
  have hnot_pe : ¬ ProjEquiv e23Lines singerDezaGraph1 :=
    fun h ↦ hnot_deza ((ProjEquiv.isQDeza_iff h).mpr isQDeza_singerDezaGraph1)
  exact ⟨hreg, h63, hH0, hH1, hH2, hgood20, hnot_deza, hnot_pe⟩

end NonSingerWitness

end Papers.arxiv_2405_13230
