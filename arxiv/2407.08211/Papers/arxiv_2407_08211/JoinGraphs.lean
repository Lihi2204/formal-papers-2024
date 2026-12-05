module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Sivakumaran, K. Sankar, S. Prabhu,
   "Distance Antimagic Labeling of Zero-Divisor Graphs", arXiv:2407.08211,
   https://arxiv.org/abs/2407.08211v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08211.Defs

/-!
# Distance Antimagic Labelings of Join Graphs

This module formalizes in Lean 4 under standard Lean axioms the join-graph non-existence and
characterization results for distance antimagic labelings of zero-divisor graphs from Section 2 of
V. Sivakumaran, K. Sankar, and S. Prabhu, *"Distance Antimagic Labeling of Zero-Divisor Graphs"*
(`arXiv:2407.08211`).

## Main declarations

All declarations below belong to `Papers.arxiv_2407_08211`:

* `not_admitsDAML_zeroDivisorGraph_two_mul_join_zmod_four`
* `not_admitsDAML_zeroDivisorGraph_two_mul_join`
* `not_admitsDAML_zeroDivisorGraph_two_mul_join_zmod_six`
* `not_admitsDAML_zeroDivisorGraph_two_mul_join_zmod_nine`
* `not_admitsDAML_zeroDivisorGraph_two_mul_join_zmod_six_compl`
* `not_admitsDAML_zeroDivisorGraph_two_mul_join_zmod_nine_compl`
* `not_admitsDAML_zeroDivisorGraph_three_mul_join`
* `not_admitsDAML_zeroDivisorGraph_three_mul_join_zmod_four`
* `not_admitsDAML_zeroDivisorGraph_three_mul_join_zmod_six`
* `not_admitsDAML_zeroDivisorGraph_three_mul_join_zmod_nine`
* `not_admitsDAML_zeroDivisorGraph_three_mul_join_zmod_six_compl`
* `not_admitsDAML_zeroDivisorGraph_three_mul_join_zmod_nine_compl`
* `admitsDAML_disjointUnion_zmod_nine_join_zmod_four_iff`
* `not_admitsDAML_disjointUnion_zmod_six_join_zmod_four`
* `not_admitsDAML_disjointUnion_zmod_six_join_zmod_nine`
* `not_admitsDAML_disjointUnion_zmod_six_join_zmod_nine_compl`
* `admitsDAML_disjointUnion_zmod_six_compl_join_zmod_nine_iff`
* `paperZModSixComplJoinThreeZModNineLabeling`
* `bijOn_paperZModSixComplJoinThreeZModNineLabeling`
* `not_isDistanceAntimagicLabeling_paper_zmod_six_compl_join_three_zmod_nine`

## Source correspondence

* Theorem 2.1 (`dalzdg3.tex`, lines 84–87):
  `not_admitsDAML_zeroDivisorGraph_two_mul_join_zmod_four`.
* Theorem 2.2 (`dalzdg3.tex`, lines 110–112):
  `not_admitsDAML_zeroDivisorGraph_two_mul_join` and its four specializations.
* Theorem 2.3 (`dalzdg3.tex`, lines 113–115):
  `not_admitsDAML_zeroDivisorGraph_three_mul_join` and its five specializations.
* Theorem 2.4 (`dalzdg3.tex`, lines 117–119, standing `m, n ≥ 1` at line 123):
  `admitsDAML_disjointUnion_zmod_nine_join_zmod_four_iff`.
* Theorem 2.5 (`dalzdg3.tex`, lines 169–171):
  `not_admitsDAML_disjointUnion_zmod_six_join_zmod_four`.
* Theorem 2.6 (`dalzdg3.tex`, lines 190–192):
  `not_admitsDAML_disjointUnion_zmod_six_join_zmod_nine`.
* Corollary 2.1 (`dalzdg3.tex`, lines 208–210):
  `not_admitsDAML_disjointUnion_zmod_six_join_zmod_nine_compl`.
* Theorem 2.7 (`dalzdg3.tex`, lines 217–220, standing `m, n ≥ 1` at line 225):
  `admitsDAML_disjointUnion_zmod_six_compl_join_zmod_nine_iff`.

## Formalization Notes

* In the proof of Theorem 2.7 (`dalzdg3.tex`, lines 250–257), the paper assigns `f(v_i) = i` with
  `{1, ..., 2n}` on `n Γ(ℤ₉)` and `{2n + 1, 2n + 2, 2n + 3}` on `Γ(ℤ₆)ᶜ`. At `n = 3` (`N = 6`),
  this labeling fails because `w(v_3) = w(v_8) = 28` and `w(v_6) = w(v_7) = 29`
  (see `not_isDistanceAntimagicLabeling_paper_zmod_six_compl_join_three_zmod_nine`); at `n = 4`
  (`N = 8`), `w(v_5) = w(v_{11}) = 36` collides. The statement itself remains true: for `n = 1`
  the paper's `f(v_i) = i` labeling works, and for all `n ≥ 2` it is repaired by assigning
  `{1, 2, 3}` to `Γ(ℤ₆)ᶜ` (`2 ↦ 1`, `4 ↦ 2`, `3 ↦ 3`) and `{4, ..., 2n + 3}` to `n Γ(ℤ₉)`.
-/

public section

namespace Papers.arxiv_2407_08211

/-! ### 1. Non-Existence of DAML for Joins with `Γ(ℤ_{2m})` and `Γ(ℤ_{3m})` -/

private lemma exists_ne_neighborSet_eq_zeroDivisorGraph_prime_mul {p m : ℕ} (hp : p.Prime)
    (hm : m.Prime) (hpne : p ≠ m) (hm3 : 3 ≤ m) :
    ∃ u v : Ring.nonZeroZeroDivisors (ZMod (p * m)),
      u ≠ v ∧
      (SimpleGraph.zeroDivisorGraph (ZMod (p * m))).neighborSet u =
        (SimpleGraph.zeroDivisorGraph (ZMod (p * m))).neighborSet v := by
  let φ := SimpleGraph.zeroDivisorGraphSemiprimeIso (p := p) (q := m) hp hm hpne
  refine (exists_ne_neighborSet_eq_congr φ).mpr ?_
  refine ⟨Sum.inl ⟨0, by omega⟩, Sum.inl ⟨1, by omega⟩, ?_, ?_⟩
  · intro h
    have hv := congrArg Fin.val (Sum.inl.inj h)
    norm_num at hv
  · rw [neighborSet_completeBipartiteGraph_inl, neighborSet_completeBipartiteGraph_inl]

/-- For every prime `m ≥ 3`, the join `Γ(ℤ_{2m}) + Γ(ℤ₄)` does not admit a distance antimagic
labeling. -/
theorem not_admitsDAML_zeroDivisorGraph_two_mul_join_zmod_four {m : ℕ} (hm : m.Prime)
    (hm3 : 3 ≤ m) :
    ¬ AdmitsDAML
      ((SimpleGraph.zeroDivisorGraph (ZMod (2 * m))).join
        (SimpleGraph.zeroDivisorGraph (ZMod 4))) := by
  obtain ⟨u, v, huv, hN⟩ :=
    exists_ne_neighborSet_eq_zeroDivisorGraph_prime_mul Nat.prime_two hm (by omega) hm3
  exact not_admitsDAML_join_left_of_exists_ne_neighborSet_eq
    (SimpleGraph.zeroDivisorGraph (ZMod 4)) huv hN

/-- For every prime `m ≥ 3` and every simple graph `G`, the join `Γ(ℤ_{2m}) + G` does not admit
a distance antimagic labeling. -/
theorem not_admitsDAML_zeroDivisorGraph_two_mul_join {W : Type*} {m : ℕ} (hm : m.Prime)
    (hm3 : 3 ≤ m) (G : SimpleGraph W) :
    ¬ AdmitsDAML ((SimpleGraph.zeroDivisorGraph (ZMod (2 * m))).join G) := by
  obtain ⟨u, v, huv, hN⟩ :=
    exists_ne_neighborSet_eq_zeroDivisorGraph_prime_mul Nat.prime_two hm (by omega) hm3
  exact not_admitsDAML_join_left_of_exists_ne_neighborSet_eq G huv hN

/-- For every prime `m ≥ 3`, the join `Γ(ℤ_{2m}) + Γ(ℤ₆)` does not admit a distance antimagic
labeling. -/
theorem not_admitsDAML_zeroDivisorGraph_two_mul_join_zmod_six {m : ℕ} (hm : m.Prime)
    (hm3 : 3 ≤ m) :
    ¬ AdmitsDAML
      ((SimpleGraph.zeroDivisorGraph (ZMod (2 * m))).join
        (SimpleGraph.zeroDivisorGraph (ZMod 6))) :=
  not_admitsDAML_zeroDivisorGraph_two_mul_join hm hm3 (SimpleGraph.zeroDivisorGraph (ZMod 6))

/-- For every prime `m ≥ 3`, the join `Γ(ℤ_{2m}) + Γ(ℤ₉)` does not admit a distance antimagic
labeling. -/
theorem not_admitsDAML_zeroDivisorGraph_two_mul_join_zmod_nine {m : ℕ} (hm : m.Prime)
    (hm3 : 3 ≤ m) :
    ¬ AdmitsDAML
      ((SimpleGraph.zeroDivisorGraph (ZMod (2 * m))).join
        (SimpleGraph.zeroDivisorGraph (ZMod 9))) :=
  not_admitsDAML_zeroDivisorGraph_two_mul_join hm hm3 (SimpleGraph.zeroDivisorGraph (ZMod 9))

/-- For every prime `m ≥ 3`, the join `Γ(ℤ_{2m}) + (Γ(ℤ₆))ᶜ` does not admit a distance antimagic
labeling. -/
theorem not_admitsDAML_zeroDivisorGraph_two_mul_join_zmod_six_compl {m : ℕ} (hm : m.Prime)
    (hm3 : 3 ≤ m) :
    ¬ AdmitsDAML
      ((SimpleGraph.zeroDivisorGraph (ZMod (2 * m))).join
        (SimpleGraph.zeroDivisorGraph (ZMod 6))ᶜ) :=
  not_admitsDAML_zeroDivisorGraph_two_mul_join hm hm3 (SimpleGraph.zeroDivisorGraph (ZMod 6))ᶜ

/-- For every prime `m ≥ 3`, the join `Γ(ℤ_{2m}) + (Γ(ℤ₉))ᶜ` does not admit a distance antimagic
labeling. -/
theorem not_admitsDAML_zeroDivisorGraph_two_mul_join_zmod_nine_compl {m : ℕ} (hm : m.Prime)
    (hm3 : 3 ≤ m) :
    ¬ AdmitsDAML
      ((SimpleGraph.zeroDivisorGraph (ZMod (2 * m))).join
        (SimpleGraph.zeroDivisorGraph (ZMod 9))ᶜ) :=
  not_admitsDAML_zeroDivisorGraph_two_mul_join hm hm3 (SimpleGraph.zeroDivisorGraph (ZMod 9))ᶜ

/-- For every prime `m ≥ 5` and every simple graph `G`, the join `Γ(ℤ_{3m}) + G` does not admit
a distance antimagic labeling. -/
theorem not_admitsDAML_zeroDivisorGraph_three_mul_join {W : Type*} {m : ℕ} (hm : m.Prime)
    (hm5 : 5 ≤ m) (G : SimpleGraph W) :
    ¬ AdmitsDAML ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).join G) := by
  obtain ⟨u, v, huv, hN⟩ :=
    exists_ne_neighborSet_eq_zeroDivisorGraph_prime_mul Nat.prime_three hm (by omega) (by omega)
  exact not_admitsDAML_join_left_of_exists_ne_neighborSet_eq G huv hN

/-- For every prime `m ≥ 5`, the join `Γ(ℤ_{3m}) + Γ(ℤ₄)` does not admit a distance antimagic
labeling. -/
theorem not_admitsDAML_zeroDivisorGraph_three_mul_join_zmod_four {m : ℕ} (hm : m.Prime)
    (hm5 : 5 ≤ m) :
    ¬ AdmitsDAML
      ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).join
        (SimpleGraph.zeroDivisorGraph (ZMod 4))) :=
  not_admitsDAML_zeroDivisorGraph_three_mul_join hm hm5 (SimpleGraph.zeroDivisorGraph (ZMod 4))

/-- For every prime `m ≥ 5`, the join `Γ(ℤ_{3m}) + Γ(ℤ₆)` does not admit a distance antimagic
labeling. -/
theorem not_admitsDAML_zeroDivisorGraph_three_mul_join_zmod_six {m : ℕ} (hm : m.Prime)
    (hm5 : 5 ≤ m) :
    ¬ AdmitsDAML
      ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).join
        (SimpleGraph.zeroDivisorGraph (ZMod 6))) :=
  not_admitsDAML_zeroDivisorGraph_three_mul_join hm hm5 (SimpleGraph.zeroDivisorGraph (ZMod 6))

/-- For every prime `m ≥ 5`, the join `Γ(ℤ_{3m}) + Γ(ℤ₉)` does not admit a distance antimagic
labeling. -/
theorem not_admitsDAML_zeroDivisorGraph_three_mul_join_zmod_nine {m : ℕ} (hm : m.Prime)
    (hm5 : 5 ≤ m) :
    ¬ AdmitsDAML
      ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).join
        (SimpleGraph.zeroDivisorGraph (ZMod 9))) :=
  not_admitsDAML_zeroDivisorGraph_three_mul_join hm hm5 (SimpleGraph.zeroDivisorGraph (ZMod 9))

/-- For every prime `m ≥ 5`, the join `Γ(ℤ_{3m}) + (Γ(ℤ₆))ᶜ` does not admit a distance antimagic
labeling. -/
theorem not_admitsDAML_zeroDivisorGraph_three_mul_join_zmod_six_compl {m : ℕ} (hm : m.Prime)
    (hm5 : 5 ≤ m) :
    ¬ AdmitsDAML
      ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).join
        (SimpleGraph.zeroDivisorGraph (ZMod 6))ᶜ) :=
  not_admitsDAML_zeroDivisorGraph_three_mul_join hm hm5 (SimpleGraph.zeroDivisorGraph (ZMod 6))ᶜ

/-- For every prime `m ≥ 5`, the join `Γ(ℤ_{3m}) + (Γ(ℤ₉))ᶜ` does not admit a distance antimagic
labeling. -/
theorem not_admitsDAML_zeroDivisorGraph_three_mul_join_zmod_nine_compl {m : ℕ} (hm : m.Prime)
    (hm5 : 5 ≤ m) :
    ¬ AdmitsDAML
      ((SimpleGraph.zeroDivisorGraph (ZMod (3 * m))).join
        (SimpleGraph.zeroDivisorGraph (ZMod 9))ᶜ) :=
  not_admitsDAML_zeroDivisorGraph_three_mul_join hm hm5 (SimpleGraph.zeroDivisorGraph (ZMod 9))ᶜ

/-! ### 2. Characterization of `m Γ(ℤ₉) + n Γ(ℤ₄)` -/

private lemma sum_fin_four_mul_add_three (m : ℕ) :
    ∑ j : Fin m, (4 * j.val + 3) = m * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      ring

private def zmodNineJoinZModFourEquiv (m : ℕ) :
    (Σ _ : Fin m, Fin 2) ⊕ Fin 1 ≃ Fin (2 * m + 1) where
  toFun
    | Sum.inl ⟨j, k⟩ => ⟨2 * j.val + k.val, by omega⟩
    | Sum.inr _ => ⟨2 * m, by omega⟩
  invFun i :=
    if h : i.val < 2 * m then
      Sum.inl ⟨⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩⟩
    else
      Sum.inr 0
  left_inv x := by
    rcases x with ⟨j, k⟩ | z
    · have hj := j.isLt
      have hk := k.isLt
      have hlt : 2 * j.val + k.val < 2 * m := by omega
      simp only [hlt, ↓reduceDIte, Sum.inl.injEq]
      exact Sigma.ext (Fin.ext (by dsimp; omega)) (heq_of_eq (Fin.ext (by dsimp; omega)))
    · simp only [lt_self_iff_false, ↓reduceDIte, Sum.inr.injEq]
      exact (Fin.eq_zero z).symm
  right_inv i := by
    by_cases h : i.val < 2 * m
    · simp only [h, ↓reduceDIte]
      ext
      dsimp only
      omega
    · simp only [h, ↓reduceDIte]
      ext
      dsimp only
      have hi := i.isLt
      omega

private lemma admitsDAML_disjointUnion_completeTwo_join_bot_one (m : ℕ) (hm : 1 ≤ m) :
    AdmitsDAML
      ((SimpleGraph.disjointUnion fun _ : Fin m ↦ SimpleGraph.completeGraph (Fin 2)).join
        (⊥ : SimpleGraph (Fin 1))) := by
  classical
  let G :=
    (SimpleGraph.disjointUnion fun _ : Fin m ↦ SimpleGraph.completeGraph (Fin 2)).join
      (⊥ : SimpleGraph (Fin 1))
  let f : (Σ _ : Fin m, Fin 2) ⊕ Fin 1 → ℕ := fun v ↦ (zmodNineJoinZModFourEquiv m v).val + 1
  have hf_inl : ∀ (j : Fin m) (k : Fin 2), f (Sum.inl ⟨j, k⟩) = 2 * j.val + k.val + 1 :=
    fun _ _ ↦ rfl
  have hf_inr : ∀ z : Fin 1, f (Sum.inr z) = 2 * m + 1 := fun _ ↦ rfl
  have hw_inl : ∀ (j : Fin m) (k : Fin 2),
      distanceWeight G f (Sum.inl ⟨j, k⟩) = 2 * m + 2 * j.val + (3 - k.val) := by
    intro j k
    rw [distanceWeight_eq_sum_neighborFinset]
    let k' : Fin 2 := ⟨1 - k.val, by omega⟩
    have hnf : G.neighborFinset (Sum.inl ⟨j, k⟩) = {Sum.inl ⟨j, k'⟩, Sum.inr 0} := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases y with ⟨j', y'⟩ | z
      · simp only [G, SimpleGraph.join_adj_inl, SimpleGraph.disjointUnion_adj,
          SimpleGraph.top_adj, Sum.inl.injEq, Sigma.mk.inj_iff, reduceCtorEq, or_false]
        constructor
        · rintro ⟨rfl, hne⟩
          refine ⟨rfl, heq_of_eq ?_⟩
          fin_cases k <;> fin_cases y' <;> simp_all [k']
        · rintro ⟨rfl, hy⟩
          have hy' : y' = k' := eq_of_heq hy
          subst hy'
          refine ⟨rfl, ?_⟩
          fin_cases k <;> simp [k']
      · simp only [G, SimpleGraph.join_adj_inl_inr, reduceCtorEq, false_or, Sum.inr.injEq,
          true_iff]
        exact Fin.eq_zero z
    rw [hnf, Finset.sum_pair (by simp), hf_inl, hf_inr]
    fin_cases k <;> simp [k'] <;> omega
  have hw_inr : ∀ z : Fin 1, distanceWeight G f (Sum.inr z) = m * (2 * m + 1) := by
    intro z
    rw [distanceWeight_eq_sum_neighborFinset]
    have hnf : G.neighborFinset (Sum.inr z) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_univ,
        Function.Embedding.coeFn_mk, true_and]
      rcases y with x | w
      · exact ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ SimpleGraph.join_adj_inr_inl _ _⟩
      · simp [G, SimpleGraph.join_adj_inr]
    rw [hnf, Finset.sum_map, Function.Embedding.coeFn_mk, Fintype.sum_sigma]
    simp_rw [Fin.sum_univ_two, hf_inl]
    have hsum : ∑ j : Fin m, (2 * j.val + (0 : Fin 2).val + 1 +
        (2 * j.val + (1 : Fin 2).val + 1)) = ∑ j : Fin m, (4 * j.val + 3) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
      omega
    rw [hsum, sum_fin_four_mul_add_three]
  refine admitsDAML_of_equiv_fin G (zmodNineJoinZModFourEquiv m) ?_
  intro u v huv
  rcases u with ⟨ju, ku⟩ | zu <;> rcases v with ⟨jv, kv⟩ | zv
  · rw [hw_inl, hw_inl] at huv
    fin_cases ku <;> fin_cases kv <;> dsimp only at huv
    · have : ju = jv := Fin.ext (by omega)
      subst this; rfl
    · omega
    · omega
    · have : ju = jv := Fin.ext (by omega)
      subst this; rfl
  · rw [hw_inl, hw_inr] at huv
    rcases eq_or_lt_of_le hm with rfl | hm2
    · have : ju.val = 0 := by omega
      fin_cases ku <;> simp at huv
    · have hbig : 4 * m + 1 < m * (2 * m + 1) := by nlinarith
      have hju := ju.isLt
      fin_cases ku <;> simp at huv <;> omega
  · rw [hw_inr, hw_inl] at huv
    rcases eq_or_lt_of_le hm with rfl | hm2
    · have : jv.val = 0 := by omega
      fin_cases kv <;> simp at huv
    · have hbig : 4 * m + 1 < m * (2 * m + 1) := by nlinarith
      have hjv := jv.isLt
      fin_cases kv <;> simp at huv <;> omega
  · rw [Fin.eq_zero zu, Fin.eq_zero zv]

/-- For all `m ≥ 1` and `n ≥ 1`, `m Γ(ℤ₉) + n Γ(ℤ₄)` admits a distance antimagic labeling if and
only if `n = 1`. -/
theorem admitsDAML_disjointUnion_zmod_nine_join_zmod_four_iff {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    AdmitsDAML
      ((SimpleGraph.disjointUnion fun _ : Fin m ↦ SimpleGraph.zeroDivisorGraph (ZMod 9)).join
        (SimpleGraph.disjointUnion fun _ : Fin n ↦ SimpleGraph.zeroDivisorGraph (ZMod 4))) ↔
      n = 1 := by
  constructor
  · intro hadm
    by_contra hn1
    have hn2 : 2 ≤ n := by omega
    have htwin : ∃ u v : (Σ _ : Fin n, Ring.nonZeroZeroDivisors (ZMod 4)),
        u ≠ v ∧
        (SimpleGraph.disjointUnion fun _ : Fin n ↦
          SimpleGraph.zeroDivisorGraph (ZMod 4)).neighborSet u =
        (SimpleGraph.disjointUnion fun _ : Fin n ↦
          SimpleGraph.zeroDivisorGraph (ZMod 4)).neighborSet v := by
      refine (exists_ne_neighborSet_eq_congr
        (isoDisjointUnionCongr fun _ : Fin n ↦ zeroDivisorGraphZModFourIso)).mpr ?_
      refine ⟨⟨⟨0, by omega⟩, 0⟩, ⟨⟨1, by omega⟩, 0⟩, ?_, ?_⟩
      · intro h
        have hv := congrArg (fun x ↦ x.1.val) h
        norm_num at hv
      · rw [neighborSet_disjointUnion_mk, neighborSet_disjointUnion_mk]
        simp
    obtain ⟨u, v, huv, hN⟩ := htwin
    exact not_admitsDAML_join_right_of_exists_ne_neighborSet_eq
      (SimpleGraph.disjointUnion fun _ : Fin m ↦ SimpleGraph.zeroDivisorGraph (ZMod 9))
      huv hN hadm
  · rintro rfl
    let φ := SimpleGraph.Iso.joinCongr
      (isoDisjointUnionCongr fun _ : Fin m ↦ zeroDivisorGraphZModNineIso)
      ((disjointUnionUniqueIso (ι := Fin 1) (SimpleGraph.zeroDivisorGraph (ZMod 4))).trans
        zeroDivisorGraphZModFourIso)
    exact (admitsDAML_congr φ).mpr (admitsDAML_disjointUnion_completeTwo_join_bot_one m hm)

/-! ### 3. Non-Existence for `m Γ(ℤ₆) + n Γ(ℤ₄)`, `m Γ(ℤ₆) + n Γ(ℤ₉)`, `m Γ(ℤ₆) + (Γ(ℤ₉))ᶜ` -/

private lemma exists_ne_neighborSet_eq_disjointUnion_zmod_six {m : ℕ} (hm : 1 ≤ m) :
    ∃ u v : (Σ _ : Fin m, Ring.nonZeroZeroDivisors (ZMod 6)),
      u ≠ v ∧
      (SimpleGraph.disjointUnion fun _ : Fin m ↦
        SimpleGraph.zeroDivisorGraph (ZMod 6)).neighborSet u =
      (SimpleGraph.disjointUnion fun _ : Fin m ↦
        SimpleGraph.zeroDivisorGraph (ZMod 6)).neighborSet v := by
  refine (exists_ne_neighborSet_eq_congr
    (isoDisjointUnionCongr fun _ : Fin m ↦ zeroDivisorGraphZModSixIso)).mpr ?_
  have h02 : (SimpleGraph.pathGraph 3).neighborSet 0 =
      (SimpleGraph.pathGraph 3).neighborSet 2 := by
    ext j
    fin_cases j <;> simp [SimpleGraph.pathGraph_adj]
  refine ⟨⟨⟨0, by omega⟩, 0⟩, ⟨⟨0, by omega⟩, 2⟩, ?_, ?_⟩
  · intro h
    have hv := congrArg (fun x ↦ x.2.val) h
    norm_num at hv
  · rw [neighborSet_disjointUnion_mk, neighborSet_disjointUnion_mk, h02]

/-- For all `m ≥ 1` and every `n : ℕ` (in particular `n ≥ 1`), `m Γ(ℤ₆) + n Γ(ℤ₄)` does not admit a
distance antimagic labeling. -/
theorem not_admitsDAML_disjointUnion_zmod_six_join_zmod_four {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ¬ AdmitsDAML
      ((SimpleGraph.disjointUnion fun _ : Fin m ↦ SimpleGraph.zeroDivisorGraph (ZMod 6)).join
        (SimpleGraph.disjointUnion fun _ : Fin n ↦ SimpleGraph.zeroDivisorGraph (ZMod 4))) := by
  obtain ⟨u, v, huv, hN⟩ := exists_ne_neighborSet_eq_disjointUnion_zmod_six hm
  exact not_admitsDAML_join_left_of_exists_ne_neighborSet_eq _ huv hN

/-- For all `m ≥ 1` and every `n : ℕ` (in particular `n ≥ 1`), `m Γ(ℤ₆) + n Γ(ℤ₉)` does not admit a
distance antimagic labeling. -/
theorem not_admitsDAML_disjointUnion_zmod_six_join_zmod_nine {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ¬ AdmitsDAML
      ((SimpleGraph.disjointUnion fun _ : Fin m ↦ SimpleGraph.zeroDivisorGraph (ZMod 6)).join
        (SimpleGraph.disjointUnion fun _ : Fin n ↦ SimpleGraph.zeroDivisorGraph (ZMod 9))) := by
  obtain ⟨u, v, huv, hN⟩ := exists_ne_neighborSet_eq_disjointUnion_zmod_six hm
  exact not_admitsDAML_join_left_of_exists_ne_neighborSet_eq _ huv hN

/-- For every `m : ℕ` (in particular `m ≥ 1`), `m Γ(ℤ₆) + (Γ(ℤ₉))ᶜ` does not admit a distance
antimagic labeling, since the two vertices of `(Γ(ℤ₉))ᶜ` have identical open neighborhoods. -/
theorem not_admitsDAML_disjointUnion_zmod_six_join_zmod_nine_compl (m : ℕ) :
    ¬ AdmitsDAML
      ((SimpleGraph.disjointUnion fun _ : Fin m ↦ SimpleGraph.zeroDivisorGraph (ZMod 6)).join
        (SimpleGraph.zeroDivisorGraph (ZMod 9))ᶜ) := by
  have htwin : ∃ u v : Ring.nonZeroZeroDivisors (ZMod 9),
      u ≠ v ∧
      ((SimpleGraph.zeroDivisorGraph (ZMod 9))ᶜ).neighborSet u =
        ((SimpleGraph.zeroDivisorGraph (ZMod 9))ᶜ).neighborSet v := by
    refine (exists_ne_neighborSet_eq_congr (isoComplCongr zeroDivisorGraphZModNineIso)).mpr ?_
    refine ⟨0, 1, by decide, ?_⟩
    ext j
    fin_cases j <;> simp
  obtain ⟨u, v, huv, hN⟩ := htwin
  exact not_admitsDAML_join_right_of_exists_ne_neighborSet_eq _ huv hN

/-! ### 4. Characterization of `m (Γ(ℤ₆))ᶜ + n Γ(ℤ₉)` & Paper Labeling Counterexample -/

private lemma sum_fin_four_mul_add_nine (n : ℕ) :
    ∑ j : Fin n, (4 * j.val + 9) = 2 * n ^ 2 + 7 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      ring

private def zmodSixComplJoinZModNineOneEquiv : Fin 3 ⊕ Fin 2 ≃ Fin 5 where
  toFun
    | Sum.inl 0 => 2
    | Sum.inl 1 => 4
    | Sum.inl 2 => 3
    | Sum.inr 0 => 0
    | Sum.inr 1 => 1
  invFun
    | 0 => Sum.inr 0
    | 1 => Sum.inr 1
    | 2 => Sum.inl 0
    | 3 => Sum.inl 2
    | 4 => Sum.inl 1
  left_inv x := by
    rcases x with a | b
    · fin_cases a <;> rfl
    · fin_cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma admitsDAML_pathThree_compl_join_completeTwo :
    AdmitsDAML (((SimpleGraph.pathGraph 3)ᶜ).join (SimpleGraph.completeGraph (Fin 2))) := by
  classical
  let G := ((SimpleGraph.pathGraph 3)ᶜ).join (SimpleGraph.completeGraph (Fin 2))
  let f : Fin 3 ⊕ Fin 2 → ℕ := fun v ↦ (zmodSixComplJoinZModNineOneEquiv v).val + 1
  refine admitsDAML_of_equiv_fin G zmodSixComplJoinZModNineOneEquiv ?_
  have hf_sum : ∀ v : Fin 3 ⊕ Fin 2,
      distanceWeight G f v =
        ∑ u ∈ G.neighborFinset v, ((zmodSixComplJoinZModNineOneEquiv u).val + 1) :=
    fun v ↦ distanceWeight_eq_sum_neighborFinset G f v
  have h0 : distanceWeight G f (Sum.inl 0) = 7 := by
    rw [hf_sum]
    have hnf : G.neighborFinset (Sum.inl 0) = {Sum.inl 2, Sum.inr 0, Sum.inr 1} := by
      ext y
      rcases y with c | d
      · fin_cases c <;> simp [G, SimpleGraph.pathGraph_adj]
      · fin_cases d <;> simp [G]
    rw [hnf]
    decide
  have h1 : distanceWeight G f (Sum.inl 1) = 3 := by
    rw [hf_sum]
    have hnf : G.neighborFinset (Sum.inl 1) = {Sum.inr 0, Sum.inr 1} := by
      ext y
      rcases y with c | d
      · fin_cases c <;> simp [G, SimpleGraph.pathGraph_adj]
      · fin_cases d <;> simp [G]
    rw [hnf]
    decide
  have h2 : distanceWeight G f (Sum.inl 2) = 6 := by
    rw [hf_sum]
    have hnf : G.neighborFinset (Sum.inl 2) = {Sum.inl 0, Sum.inr 0, Sum.inr 1} := by
      ext y
      rcases y with c | d
      · fin_cases c <;> simp [G, SimpleGraph.pathGraph_adj]
      · fin_cases d <;> simp [G]
    rw [hnf]
    decide
  have h3 : distanceWeight G f (Sum.inr 0) = 14 := by
    rw [hf_sum]
    have hnf : G.neighborFinset (Sum.inr 0) =
        {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 1} := by
      ext y
      rcases y with c | d
      · fin_cases c <;> simp [G]
      · fin_cases d <;> simp [G]
    rw [hnf]
    decide
  have h4 : distanceWeight G f (Sum.inr 1) = 13 := by
    rw [hf_sum]
    have hnf : G.neighborFinset (Sum.inr 1) =
        {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0} := by
      ext y
      rcases y with c | d
      · fin_cases c <;> simp [G]
      · fin_cases d <;> simp [G]
    rw [hnf]
    decide
  have hval : ∀ v : Fin 3 ⊕ Fin 2, distanceWeight G f v =
      match v with
      | Sum.inl a => if a.val = 0 then 7 else if a.val = 1 then 3 else 6
      | Sum.inr b => if b.val = 0 then 14 else 13 := by
    intro v
    rcases v with a | b
    · fin_cases a <;> dsimp only
      · exact h0
      · exact h1
      · exact h2
    · fin_cases b <;> dsimp only
      · exact h3
      · exact h4
  intro u v huv
  rw [hval, hval] at huv
  rcases u with au | bu <;> rcases v with av | bv
  · fin_cases au <;> fin_cases av <;> simp at huv ⊢
  · fin_cases au <;> fin_cases bv <;> simp at huv
  · fin_cases bu <;> fin_cases av <;> simp at huv
  · fin_cases bu <;> fin_cases bv <;> simp at huv ⊢

private def zmodSixComplJoinZModNineRepairedEquiv (n : ℕ) :
    Fin 3 ⊕ (Σ _ : Fin n, Fin 2) ≃ Fin (2 * n + 3) where
  toFun
    | Sum.inl 0 => ⟨0, by omega⟩
    | Sum.inl 1 => ⟨2, by omega⟩
    | Sum.inl 2 => ⟨1, by omega⟩
    | Sum.inr ⟨j, k⟩ => ⟨2 * j.val + k.val + 3, by omega⟩
  invFun i :=
    if h0 : i.val = 0 then Sum.inl 0
    else if h1 : i.val = 1 then Sum.inl 2
    else if h2 : i.val = 2 then Sum.inl 1
    else Sum.inr ⟨⟨(i.val - 3) / 2, by omega⟩, ⟨(i.val - 3) % 2, Nat.mod_lt _ (by decide)⟩⟩
  left_inv x := by
    rcases x with a | ⟨j, k⟩
    · fin_cases a <;> simp
    · have hj := j.isLt
      have hk := k.isLt
      have h0 : 2 * j.val + k.val + 3 ≠ 0 := by omega
      have h1 : 2 * j.val + k.val + 3 ≠ 1 := by omega
      have h2 : 2 * j.val + k.val + 3 ≠ 2 := by omega
      simp only [h0, ↓reduceDIte, h1, h2, Sum.inr.injEq]
      exact Sigma.ext (Fin.ext (by dsimp; omega)) (heq_of_eq (Fin.ext (by dsimp; omega)))
  right_inv i := by
    by_cases h0 : i.val = 0
    · simp [h0, Fin.ext_iff]
    · by_cases h1 : i.val = 1
      · simp [h1, Fin.ext_iff]
      · by_cases h2 : i.val = 2
        · simp [h2, Fin.ext_iff]
        · simp only [h0, ↓reduceDIte, h1, h2]
          ext
          dsimp only
          have hi := i.isLt
          omega

private lemma admitsDAML_pathThree_compl_join_disjointUnion_completeTwo (n : ℕ) (hn2 : 2 ≤ n) :
    AdmitsDAML
      (((SimpleGraph.pathGraph 3)ᶜ).join
        (SimpleGraph.disjointUnion fun _ : Fin n ↦ SimpleGraph.completeGraph (Fin 2))) := by
  classical
  let G :=
    ((SimpleGraph.pathGraph 3)ᶜ).join
      (SimpleGraph.disjointUnion fun _ : Fin n ↦ SimpleGraph.completeGraph (Fin 2))
  let f : Fin 3 ⊕ (Σ _ : Fin n, Fin 2) → ℕ :=
    fun v ↦ (zmodSixComplJoinZModNineRepairedEquiv n v).val + 1
  have hf_inl0 : f (Sum.inl 0) = 1 := rfl
  have hf_inl1 : f (Sum.inl 1) = 3 := rfl
  have hf_inl2 : f (Sum.inl 2) = 2 := rfl
  have hf_inr : ∀ (j : Fin n) (k : Fin 2), f (Sum.inr ⟨j, k⟩) = 2 * j.val + k.val + 4 :=
    fun _ _ ↦ rfl
  have hsum_inr : ∑ p : (Σ _ : Fin n, Fin 2), f (Sum.inr p) = 2 * n ^ 2 + 7 * n := by
    rw [Fintype.sum_sigma]
    simp_rw [Fin.sum_univ_two, hf_inr]
    have hcongr : ∑ j : Fin n, (2 * j.val + (0 : Fin 2).val + 4 +
        (2 * j.val + (1 : Fin 2).val + 4)) = ∑ j : Fin n, (4 * j.val + 9) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
      omega
    rw [hcongr, sum_fin_four_mul_add_nine]
  have hw_inl0 : distanceWeight G f (Sum.inl 0) = 2 * n ^ 2 + 7 * n + 2 := by
    rw [distanceWeight_eq_sum_neighborFinset]
    have hnf : G.neighborFinset (Sum.inl 0) =
        insert (Sum.inl 2) (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_map,
        Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
      rcases y with a | p
      · fin_cases a <;> simp [G, SimpleGraph.pathGraph_adj]
      · simp [G]
    rw [hnf, Finset.sum_insert (by simp), Finset.sum_map, Function.Embedding.coeFn_mk,
      hsum_inr, hf_inl2]
    omega
  have hw_inl1 : distanceWeight G f (Sum.inl 1) = 2 * n ^ 2 + 7 * n := by
    rw [distanceWeight_eq_sum_neighborFinset]
    have hnf : G.neighborFinset (Sum.inl 1) = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_univ,
        Function.Embedding.coeFn_mk, true_and]
      rcases y with a | p
      · fin_cases a <;> simp [G, SimpleGraph.pathGraph_adj]
      · simp [G]
    rw [hnf, Finset.sum_map, Function.Embedding.coeFn_mk, hsum_inr]
  have hw_inl2 : distanceWeight G f (Sum.inl 2) = 2 * n ^ 2 + 7 * n + 1 := by
    rw [distanceWeight_eq_sum_neighborFinset]
    have hnf : G.neighborFinset (Sum.inl 2) =
        insert (Sum.inl 0) (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_map,
        Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
      rcases y with a | p
      · fin_cases a <;> simp [G, SimpleGraph.pathGraph_adj]
      · simp [G]
    rw [hnf, Finset.sum_insert (by simp), Finset.sum_map, Function.Embedding.coeFn_mk,
      hsum_inr, hf_inl0]
    omega
  have hw_inl : ∀ a : Fin 3, distanceWeight G f (Sum.inl a) =
      2 * n ^ 2 + 7 * n + (if a.val = 0 then 2 else if a.val = 1 then 0 else 1) := by
    intro a
    fin_cases a <;> dsimp only
    · exact hw_inl0
    · exact hw_inl1
    · exact hw_inl2
  have hw_inr : ∀ (j : Fin n) (k : Fin 2),
      distanceWeight G f (Sum.inr ⟨j, k⟩) = 2 * j.val + (11 - k.val) := by
    intro j k
    rw [distanceWeight_eq_sum_neighborFinset]
    let k' : Fin 2 := ⟨1 - k.val, by omega⟩
    have hnf : G.neighborFinset (Sum.inr ⟨j, k⟩) =
        insert (Sum.inr ⟨j, k'⟩) (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_map,
        Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
      rcases y with a | ⟨j', y'⟩
      · simp [G]
      · simp only [G, SimpleGraph.join_adj_inr, SimpleGraph.disjointUnion_adj,
          SimpleGraph.top_adj, Sum.inr.injEq, Sigma.mk.inj_iff, reduceCtorEq, exists_false,
          or_false]
        constructor
        · rintro ⟨rfl, hne⟩
          refine ⟨rfl, heq_of_eq ?_⟩
          fin_cases k <;> fin_cases y' <;> simp_all [k']
        · rintro ⟨rfl, hy⟩
          have hy' : y' = k' := eq_of_heq hy
          subst hy'
          refine ⟨rfl, ?_⟩
          fin_cases k <;> simp [k']
    rw [hnf, Finset.sum_insert (by simp), Finset.sum_map, Function.Embedding.coeFn_mk,
      Fin.sum_univ_three, hf_inl0, hf_inl1, hf_inl2, hf_inr]
    fin_cases k <;> simp [k']
  have hsep : 2 * n + 9 < 2 * n ^ 2 + 7 * n := by nlinarith
  refine admitsDAML_of_equiv_fin G (zmodSixComplJoinZModNineRepairedEquiv n) ?_
  intro u v huv
  rcases u with au | ⟨ju, ku⟩ <;> rcases v with av | ⟨jv, kv⟩
  · rw [hw_inl, hw_inl] at huv
    fin_cases au <;> fin_cases av <;> simp at huv ⊢
  · have hjv := jv.isLt
    rw [hw_inl, hw_inr] at huv
    fin_cases au <;> fin_cases kv <;> simp at huv <;> omega
  · have hju := ju.isLt
    rw [hw_inr, hw_inl] at huv
    fin_cases ku <;> fin_cases av <;> simp at huv <;> omega
  · rw [hw_inr, hw_inr] at huv
    fin_cases ku <;> fin_cases kv <;> dsimp only at huv
    · have : ju = jv := Fin.ext (by omega)
      subst this; rfl
    · omega
    · omega
    · have : ju = jv := Fin.ext (by omega)
      subst this; rfl

/-- For all `m ≥ 1` and `n ≥ 1`, `m (Γ(ℤ₆))ᶜ + n Γ(ℤ₉)` admits a distance antimagic labeling if
and only if `m = 1`. -/
theorem admitsDAML_disjointUnion_zmod_six_compl_join_zmod_nine_iff {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    AdmitsDAML
      ((SimpleGraph.disjointUnion fun _ : Fin m ↦ (SimpleGraph.zeroDivisorGraph (ZMod 6))ᶜ).join
        (SimpleGraph.disjointUnion fun _ : Fin n ↦ SimpleGraph.zeroDivisorGraph (ZMod 9))) ↔
      m = 1 := by
  constructor
  · intro hadm
    by_contra hm1
    have hm2 : 2 ≤ m := by omega
    have htwin : ∃ u v : (Σ _ : Fin m, Ring.nonZeroZeroDivisors (ZMod 6)),
        u ≠ v ∧
        (SimpleGraph.disjointUnion fun _ : Fin m ↦
          (SimpleGraph.zeroDivisorGraph (ZMod 6))ᶜ).neighborSet u =
        (SimpleGraph.disjointUnion fun _ : Fin m ↦
          (SimpleGraph.zeroDivisorGraph (ZMod 6))ᶜ).neighborSet v := by
      refine (exists_ne_neighborSet_eq_congr
        (isoDisjointUnionCongr fun _ : Fin m ↦ isoComplCongr zeroDivisorGraphZModSixIso)).mpr ?_
      have hiso1 : ((SimpleGraph.pathGraph 3)ᶜ).neighborSet 1 = ∅ := by
        ext j
        fin_cases j <;> simp [SimpleGraph.pathGraph_adj]
      refine ⟨⟨⟨0, by omega⟩, 1⟩, ⟨⟨1, by omega⟩, 1⟩, ?_, ?_⟩
      · intro h
        have hv := congrArg (fun x ↦ x.1.val) h
        norm_num at hv
      · rw [neighborSet_disjointUnion_mk, neighborSet_disjointUnion_mk, hiso1]
        simp only [Set.image_empty]
    obtain ⟨u, v, huv, hN⟩ := htwin
    exact not_admitsDAML_join_left_of_exists_ne_neighborSet_eq _ huv hN hadm
  · rintro rfl
    rcases eq_or_lt_of_le hn with rfl | hn2
    · let φ := SimpleGraph.Iso.joinCongr
        ((disjointUnionUniqueIso (ι := Fin 1) (SimpleGraph.zeroDivisorGraph (ZMod 6))ᶜ).trans
          (isoComplCongr zeroDivisorGraphZModSixIso))
        ((disjointUnionUniqueIso (ι := Fin 1) (SimpleGraph.zeroDivisorGraph (ZMod 9))).trans
          zeroDivisorGraphZModNineIso)
      exact (admitsDAML_congr φ).mpr admitsDAML_pathThree_compl_join_completeTwo
    · let φ := SimpleGraph.Iso.joinCongr
        ((disjointUnionUniqueIso (ι := Fin 1) (SimpleGraph.zeroDivisorGraph (ZMod 6))ᶜ).trans
          (isoComplCongr zeroDivisorGraphZModSixIso))
        (isoDisjointUnionCongr fun _ : Fin n ↦ zeroDivisorGraphZModNineIso)
      exact (admitsDAML_congr φ).mpr
        (admitsDAML_pathThree_compl_join_disjointUnion_completeTwo n hn2)

/-- The paper's vertex labeling `v_i ↦ i` on `(Γ(ℤ₆))ᶜ + 3 Γ(ℤ₉)`, assigning `{1, …, 6}` to
`3 Γ(ℤ₉)` and `{7, 8, 9}` to `(Γ(ℤ₆))ᶜ` (`2 ↦ 7`, `4 ↦ 8`, `3 ↦ 9`). -/
def paperZModSixComplJoinThreeZModNineLabeling :
    (Σ _ : Fin 1, Ring.nonZeroZeroDivisors (ZMod 6)) ⊕
      (Σ _ : Fin 3, Ring.nonZeroZeroDivisors (ZMod 9)) → ℕ
  | Sum.inl ⟨_, y⟩ =>
      match zeroDivisorGraphZModSixIso y with
      | 0 => 7
      | 1 => 9
      | 2 => 8
  | Sum.inr ⟨j, x⟩ => 2 * j.val + (zeroDivisorGraphZModNineIso x).val + 1

@[simp] theorem paperZModSixComplJoinThreeZModNineLabeling_apply_inl
    (p : Σ _ : Fin 1, Ring.nonZeroZeroDivisors (ZMod 6)) :
    paperZModSixComplJoinThreeZModNineLabeling (Sum.inl p) =
      match zeroDivisorGraphZModSixIso p.2 with
      | 0 => 7
      | 1 => 9
      | 2 => 8 := by rfl

@[simp] theorem paperZModSixComplJoinThreeZModNineLabeling_apply_inr
    (q : Σ _ : Fin 3, Ring.nonZeroZeroDivisors (ZMod 9)) :
    paperZModSixComplJoinThreeZModNineLabeling (Sum.inr q) =
      2 * q.1.val + (zeroDivisorGraphZModNineIso q.2).val + 1 := by rfl

private def paperCoreThreeEquiv : Fin 3 ⊕ (Σ _ : Fin 3, Fin 2) ≃ Fin 9 where
  toFun
    | Sum.inl 0 => 6
    | Sum.inl 1 => 8
    | Sum.inl 2 => 7
    | Sum.inr ⟨j, k⟩ => ⟨2 * j.val + k.val, by omega⟩
  invFun i :=
    if h6 : i.val = 6 then Sum.inl 0
    else if h7 : i.val = 7 then Sum.inl 2
    else if h8 : i.val = 8 then Sum.inl 1
    else Sum.inr ⟨⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩⟩
  left_inv x := by
    rcases x with a | ⟨j, k⟩
    · fin_cases a <;> simp
    · fin_cases j <;> fin_cases k <;> simp
  right_inv i := by fin_cases i <;> simp

private lemma paperLabeling_eq_core_comp :
    let φ := SimpleGraph.Iso.joinCongr
      ((disjointUnionUniqueIso (ι := Fin 1) (SimpleGraph.zeroDivisorGraph (ZMod 6))ᶜ).trans
        (isoComplCongr zeroDivisorGraphZModSixIso))
      (isoDisjointUnionCongr fun _ : Fin 3 ↦ zeroDivisorGraphZModNineIso)
    paperZModSixComplJoinThreeZModNineLabeling =
      (fun v ↦ (paperCoreThreeEquiv v).val + 1) ∘ φ := by
  ext (⟨i, y⟩ | ⟨j, x⟩)
  · dsimp [paperZModSixComplJoinThreeZModNineLabeling]
    generalize hz : zeroDivisorGraphZModSixIso y = z
    fin_cases z <;> simp [hz, paperCoreThreeEquiv]
  · simp [paperZModSixComplJoinThreeZModNineLabeling, paperCoreThreeEquiv]

/-- The paper's labeling on `(Γ(ℤ₆))ᶜ + 3 Γ(ℤ₉)` maps the `9` vertices bijectively onto
`{1, …, 9}`. -/
theorem bijOn_paperZModSixComplJoinThreeZModNineLabeling :
    Set.BijOn paperZModSixComplJoinThreeZModNineLabeling Set.univ (Set.Icc 1 9) := by
  let φ := SimpleGraph.Iso.joinCongr
    ((disjointUnionUniqueIso (ι := Fin 1) (SimpleGraph.zeroDivisorGraph (ZMod 6))ᶜ).trans
      (isoComplCongr zeroDivisorGraphZModSixIso))
    (isoDisjointUnionCongr fun _ : Fin 3 ↦ zeroDivisorGraphZModNineIso)
  rw [paperLabeling_eq_core_comp]
  have hbij : Set.BijOn (fun v ↦ (paperCoreThreeEquiv v).val + 1) Set.univ (Set.Icc 1 9) := by
    refine ⟨fun v _ ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt (paperCoreThreeEquiv v).isLt⟩,
      fun u _ v _ huv ↦ paperCoreThreeEquiv.injective (Fin.ext (Nat.succ.inj huv)),
      fun k hk ↦ ?_⟩
    rcases hk with ⟨hk1, hk9⟩
    refine ⟨paperCoreThreeEquiv.symm ⟨k - 1, by omega⟩, Set.mem_univ _, ?_⟩
    simp only [Equiv.apply_symm_apply]
    omega
  exact hbij.comp φ.toEquiv.bijective.bijOn_univ

/-- The paper's `v_i ↦ i` labeling on `(Γ(ℤ₆))ᶜ + 3 Γ(ℤ₉)` is not a distance antimagic labeling,
because vertices `v_3` and `v_8` collide at weight `28` (and `v_6` and `v_7` collide at `29`). -/
theorem not_isDistanceAntimagicLabeling_paper_zmod_six_compl_join_three_zmod_nine :
    ¬ IsDistanceAntimagicLabeling
      ((SimpleGraph.disjointUnion fun _ : Fin 1 ↦ (SimpleGraph.zeroDivisorGraph (ZMod 6))ᶜ).join
        (SimpleGraph.disjointUnion fun _ : Fin 3 ↦ SimpleGraph.zeroDivisorGraph (ZMod 9)))
      paperZModSixComplJoinThreeZModNineLabeling := by
  classical
  let φ := SimpleGraph.Iso.joinCongr
    ((disjointUnionUniqueIso (ι := Fin 1) (SimpleGraph.zeroDivisorGraph (ZMod 6))ᶜ).trans
      (isoComplCongr zeroDivisorGraphZModSixIso))
    (isoDisjointUnionCongr fun _ : Fin 3 ↦ zeroDivisorGraphZModNineIso)
  rw [paperLabeling_eq_core_comp, isDistanceAntimagicLabeling_comp_iso_iff φ]
  intro h
  have hinj := (isDistanceAntimagicLabeling_iff.mp h).2.2
  let H := ((SimpleGraph.pathGraph 3)ᶜ).join
    (SimpleGraph.disjointUnion fun _ : Fin 3 ↦ SimpleGraph.completeGraph (Fin 2))
  let core : Fin 3 ⊕ (Σ _ : Fin 3, Fin 2) → ℕ := fun v ↦ (paperCoreThreeEquiv v).val + 1
  have hsum : ∀ v : Fin 3 ⊕ (Σ _ : Fin 3, Fin 2),
      distanceWeight H core v = ∑ u ∈ H.neighborFinset v, core u :=
    fun v ↦ distanceWeight_eq_sum_neighborFinset H core v
  have hw3 : distanceWeight H core (Sum.inr ⟨1, 0⟩) = 28 := by
    rw [hsum]
    have hnf : H.neighborFinset (Sum.inr ⟨1, 0⟩) =
        {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, 1⟩} := by
      ext y
      rcases y with a | ⟨j, k⟩
      · fin_cases a <;> simp [H]
      · fin_cases j <;> fin_cases k <;> simp [H]
    rw [hnf]
    decide
  have hw8 : distanceWeight H core (Sum.inl 2) = 28 := by
    rw [hsum]
    have hnf : H.neighborFinset (Sum.inl 2) =
        {Sum.inl 0, Sum.inr ⟨0, 0⟩, Sum.inr ⟨0, 1⟩, Sum.inr ⟨1, 0⟩,
          Sum.inr ⟨1, 1⟩, Sum.inr ⟨2, 0⟩, Sum.inr ⟨2, 1⟩} := by
      ext y
      rcases y with a | ⟨j, k⟩
      · fin_cases a <;> simp [H, SimpleGraph.pathGraph_adj]
      · fin_cases j <;> fin_cases k <;> simp [H]
    rw [hnf]
    decide
  have heq := hinj (hw3.trans hw8.symm)
  exact absurd heq (by decide)

end Papers.arxiv_2407_08211
