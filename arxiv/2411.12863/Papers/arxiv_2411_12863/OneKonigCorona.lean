module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim E. Levit, Eugen Mandrescu, "On corona
   of Konig-Egervary graphs", arXiv:2411.12863, https://arxiv.org/abs/2411.12863. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12863.Defs
public import Papers.arxiv_2411_12863.CoronaStructure
public import Papers.arxiv_2411_12863.KonigCorona

/-!
# Characterization of $1$-König–Egerváry Coronas and Section 3 Examples

Formalization of the pre-Theorem 2.10 path-corona family (`G₁, G₂, G₃`), Theorem 2.10, the
post-Theorem 2.10 counterexample `K_2 ∘ {K_4, K_2}`, Corollary 2.11,
Example 2.12, Corollary 2.13, and the Section 3 $2$-König–Egerváry examples (`P_4 ∘ K_2` and
`P_4 ∘ {K_2, K_2, K_2, P_3}`) from Vadim E. Levit and Eugen Mandrescu, *On corona of
König–Egerváry graphs* (`arXiv:2411.12863`), under standard Lean axioms.

## Main declarations

- **Pre-Theorem 2.10 path-corona family (`k ≥ 3`)**: `pathCoronaG1`, `pathCoronaG2`,
  `pathCoronaG3`, `isOneKonigEgervary_pathCoronaG1`, `isOneKonigEgervary_pathCoronaG2`,
  `not_isOneKonigEgervary_pathCoronaG3`.
- **Theorem 2.10**: `isOneKonigEgervary_familyCorona_iff` (disjunctive
  characterization in terms of `H[F]` being `K_0`, `K_1`, or `K_2` and the König deficiencies of
  the fibers `X_v`), plus proof-summary counterexample `erratum_th8_proof_case0_counterexample`.
- **Counterexample after Theorem 2.10**: `not_isOneKonigEgervary_K2_K4_K2`.
- **Corollary 2.11**: `isOneKonigEgervary_corona_iff` (characterizing when `H ∘ X` is
  `1`-König–Egerváry for nonempty finite `H` and `X`), plus proof-step counterexample
  `erratum_cor211_proof_counterexample`.
- **Example 2.12**: `isOneKonigEgervary_K2_K3_K1`, `isOneKonigEgervary_P3_K3_K1_K1`,
  `isOneKonigEgervary_P3_K1_K3_K1`.
- **Corollary 2.13**: `isOneKonigEgervary_corona_top_iff` (repaired sharp statement: for `n ≥ 1`,
  `H ∘ K_n` is `1`-König–Egerváry iff `(|V(H)|, n) ∈ {(1, 2), (1, 3), (2, 2)}`),
  `not_isOneKonigEgervary_K1_K4` (counterexample to the `K_1 ∘ K_4` clause), and
  `isOneKonigEgervary_corona_top_zero_iff` (`n = 0` boundary case `H ∘ K_0 ≃g H`).
- **Section 3 examples**: `isTwoKonigEgervary_P4_K2`, `isTwoKonigEgervary_P4_K2_P3`,
  `isKKonigEgervary_section3_cliques`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12863`):
- Section 2, pre-Theorem 2.10 path-corona family (`k ≥ 3`): `pathCoronaG1`, `pathCoronaG2`,
  `pathCoronaG3`, `isOneKonigEgervary_pathCoronaG1`, `isOneKonigEgervary_pathCoronaG2`,
  `not_isOneKonigEgervary_pathCoronaG3`.
- Section 2, Theorem 2.10: `isOneKonigEgervary_familyCorona_iff`,
  `erratum_th8_proof_case0_counterexample`.
- Section 2, post-Theorem 2.10 example `K_2 ∘ {K_4, K_2}`: `not_isOneKonigEgervary_K2_K4_K2`.
- Section 2, Corollary 2.11: `isOneKonigEgervary_corona_iff`,
  `erratum_cor211_proof_counterexample`.
- Section 2, Example 2.12: `isOneKonigEgervary_K2_K3_K1`, `isOneKonigEgervary_P3_K3_K1_K1`,
  `isOneKonigEgervary_P3_K1_K3_K1`.
- Section 2, Corollary 2.13: `isOneKonigEgervary_corona_top_iff` (`n ≥ 1`, repaired),
  `not_isOneKonigEgervary_K1_K4`, `isOneKonigEgervary_corona_top_zero_iff` (`n = 0`).
- Section 3 (Conclusions): `isTwoKonigEgervary_P4_K2`, `isTwoKonigEgervary_P4_K2_P3`,
  `isKKonigEgervary_section3_cliques`.

## Formalization Notes

See `README.md#formalization-notes` for details:
- Section 2, Corollary 2.13 lists `K_1 ∘ K_4` among the `1`-König–Egerváry clique coronas, but
  `K_1 ∘ K_4 ≃g K_5` has König deficiency `2` (see `not_isOneKonigEgervary_K1_K4` and Section 3).
- Section 2, Theorem 2.10 proof summary on lines 784–786 omits Case 0, whereas the theorem
  statement and final proof cover all three cases (counterexample:
  `erratum_th8_proof_case0_counterexample`).
- Section 2, Corollary 2.11 proof on lines 949–950 writes `X = K_3` in Case 0 where the statement
  allows any `1`-König–Egerváry graph without a perfect matching
  (`erratum_cor211_proof_counterexample`).
- In Corollary 2.11 and Corollary 2.13 (`n ≥ 1`), `V(H)` and `V(X)` are nonempty finite sets.
-/

@[expose] public section

namespace Papers.arxiv_2411_12863

open SimpleGraph

/-! ### 1. Theorem 2.10 -/

section OneKonigCorona

variable {V U : Type*} {W : V → Type*}

/-- Characterization of `1`-König–Egerváry family coronas: for finite base `H` and nonempty finite
fibers `X_v` with `F = coronaPerfectSet X`, `H ∘ X` is `1`-König–Egerváry iff:
- `H[F] ≃g K_0` (`F = ∅`), one fiber `X_{v_0}` is `1`-König–Egerváry, and all others are
  König–Egerváry; or
- `H[F] ≃g K_1` and every fiber `X_v` is König–Egerváry; or
- `H[F] ≃g K_2` and every fiber `X_v` is König–Egerváry. -/
theorem isOneKonigEgervary_familyCorona_iff [Fintype V] [∀ v, Fintype (W v)] [∀ v, Nonempty (W v)]
    (H : SimpleGraph V) (X : ∀ v, SimpleGraph (W v)) :
    IsOneKonigEgervary (familyCorona H X) ↔
      (Nonempty ((H.induce (coronaPerfectSet X)) ≃g (⊤ : SimpleGraph (Fin 0))) ∧
          ∃ v₀ : V, IsOneKonigEgervary (X v₀) ∧ ∀ v : V, v ≠ v₀ → IsKonigEgervary (X v)) ∨
        (Nonempty ((H.induce (coronaPerfectSet X)) ≃g (⊤ : SimpleGraph (Fin 1))) ∧
          ∀ v : V, IsKonigEgervary (X v)) ∨
        (Nonempty ((H.induce (coronaPerfectSet X)) ≃g (⊤ : SimpleGraph (Fin 2))) ∧
          ∀ v : V, IsKonigEgervary (X v)) := by
  classical
  have hbal := konigDeficiency_familyCorona_add H X
  have hF_le_half : 2 * (H.induce (coronaPerfectSet X)).maxMatchingSize ≤
      Fintype.card (coronaPerfectSet X) :=
    (H.induce (coronaPerfectSet X)).two_mul_maxMatchingSize_le_card
  rw [isOneKonigEgervary_iff_isKKonigEgervary_one, isKKonigEgervary_iff]
  constructor
  · intro hκ
    have hF_ge : ((Fintype.card (coronaPerfectSet X) : ℤ) - 1 : ℤ) ≤
        ((H.induce (coronaPerfectSet X)).maxMatchingSize : ℤ) := by omega
    have hlem := (lemma_two_nine (H.induce (coronaPerfectSet X))).mp ⟨hF_ge, hF_le_half⟩
    rcases hlem with h0 | h1 | h2
    · obtain ⟨e0⟩ := h0
      left
      have hcard0 : Fintype.card (coronaPerfectSet X) = 0 := by
        simpa using e0.card_eq
      have hmu0 : (H.induce (coronaPerfectSet X)).maxMatchingSize = 0 := by omega
      have hsum1 : ∑ v : V, konigDeficiency (X v) = 1 := by omega
      refine ⟨⟨e0⟩, ?_⟩
      obtain ⟨v₀, hv₀mem, hv₀pos⟩ : ∃ v₀ ∈ (Finset.univ : Finset V), 0 < konigDeficiency (X v₀) :=
        by
          by_contra hnone
          push Not at hnone
          have hzero : ∑ v : V, konigDeficiency (X v) = 0 :=
            Finset.sum_eq_zero fun v hv ↦ Nat.eq_zero_of_le_zero (hnone v hv)
          omega
      have hsplit : konigDeficiency (X v₀) +
          ∑ v ∈ Finset.univ.erase v₀, konigDeficiency (X v) = 1 := by
        simpa [add_comm] using
          (Finset.sum_erase_add Finset.univ (fun v ↦ konigDeficiency (X v)) hv₀mem).trans hsum1
      have hv₀eq1 : konigDeficiency (X v₀) = 1 := by omega
      have hrest0 : ∑ v ∈ Finset.univ.erase v₀, konigDeficiency (X v) = 0 := by omega
      refine ⟨v₀, (isOneKonigEgervary_iff_isKKonigEgervary_one _).mpr hv₀eq1, fun v hv ↦ ?_⟩
      rw [isKonigEgervary_iff_isKKonigEgervary_zero, isKKonigEgervary_iff]
      exact Finset.sum_eq_zero_iff.mp hrest0 v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
    · obtain ⟨e1⟩ := h1
      right; left
      have hcard1 : Fintype.card (coronaPerfectSet X) = 1 := by simpa using e1.card_eq
      have hmu0 : (H.induce (coronaPerfectSet X)).maxMatchingSize = 0 := by omega
      have hsum0 : ∑ v : V, konigDeficiency (X v) = 0 := by omega
      refine ⟨⟨e1⟩, fun v ↦ ?_⟩
      rw [isKonigEgervary_iff_isKKonigEgervary_zero, isKKonigEgervary_iff]
      exact Finset.sum_eq_zero_iff.mp hsum0 v (Finset.mem_univ v)
    · obtain ⟨e2⟩ := h2
      right; right
      have hcard2 : Fintype.card (coronaPerfectSet X) = 2 := by simpa using e2.card_eq
      have hmu1 : (H.induce (coronaPerfectSet X)).maxMatchingSize = 1 := by
        rw [maxMatchingSize_congr e2, maxMatchingSize_top]; decide
      have hsum0 : ∑ v : V, konigDeficiency (X v) = 0 := by omega
      refine ⟨⟨e2⟩, fun v ↦ ?_⟩
      rw [isKonigEgervary_iff_isKKonigEgervary_zero, isKKonigEgervary_iff]
      exact Finset.sum_eq_zero_iff.mp hsum0 v (Finset.mem_univ v)
  · rintro (⟨⟨e0⟩, v₀, hv₀, hrest⟩ | ⟨⟨e1⟩, hKE⟩ | ⟨⟨e2⟩, hKE⟩)
    · have hcard0 : Fintype.card (coronaPerfectSet X) = 0 := by simpa using e0.card_eq
      have hmu0 : (H.induce (coronaPerfectSet X)).maxMatchingSize = 0 := by omega
      have hsum1 : ∑ v : V, konigDeficiency (X v) = 1 := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun v ↦ konigDeficiency (X v))
          (Finset.mem_univ v₀)
        have hrest0 : ∑ v ∈ Finset.univ.erase v₀, konigDeficiency (X v) = 0 :=
          Finset.sum_eq_zero fun v hv ↦ by
            have h := hrest v (Finset.mem_erase.mp hv).1
            rwa [isKonigEgervary_iff_isKKonigEgervary_zero, isKKonigEgervary_iff] at h
        have hv₀1 : konigDeficiency (X v₀) = 1 :=
          (isOneKonigEgervary_iff_isKKonigEgervary_one _).mp hv₀
        omega
      omega
    · have hcard1 : Fintype.card (coronaPerfectSet X) = 1 := by simpa using e1.card_eq
      have hmu0 : (H.induce (coronaPerfectSet X)).maxMatchingSize = 0 := by omega
      have hsum0 : ∑ v : V, konigDeficiency (X v) = 0 := Finset.sum_eq_zero fun v _ ↦ by
        have h := hKE v
        rwa [isKonigEgervary_iff_isKKonigEgervary_zero, isKKonigEgervary_iff] at h
      omega
    · have hcard2 : Fintype.card (coronaPerfectSet X) = 2 := by simpa using e2.card_eq
      have hmu1 : (H.induce (coronaPerfectSet X)).maxMatchingSize = 1 := by
        rw [maxMatchingSize_congr e2, maxMatchingSize_top]; decide
      have hsum0 : ∑ v : V, konigDeficiency (X v) = 0 := Finset.sum_eq_zero fun v _ ↦ by
        have h := hKE v
        rwa [isKonigEgervary_iff_isKKonigEgervary_zero, isKKonigEgervary_iff] at h
      omega

private lemma coronaPerfectSet_eq_empty_iff {V : Type*} {W : V → Type*} [∀ v, Fintype (W v)]
    (X : ∀ v, SimpleGraph (W v)) :
    coronaPerfectSet X = ∅ ↔ ∀ v : V, ¬ HasPerfectMatching (X v) := by
  rw [Set.eq_empty_iff_forall_notMem]
  refine forall_congr' fun v ↦ ?_
  rw [mem_coronaPerfectSet_iff, hasPerfectMatching_iff_maxMatchingSize]

private lemma induce_iso_top_zero_iff {V : Type*} (H : SimpleGraph V) (S : Set V) :
    Nonempty ((H.induce S) ≃g (⊤ : SimpleGraph (Fin 0))) ↔ S = ∅ := by
  classical
  constructor
  · rintro ⟨e⟩
    rw [Set.eq_empty_iff_forall_notMem]
    intro v hv
    exact Fin.elim0 (e ⟨v, hv⟩)
  · intro hS
    refine ⟨⟨⟨fun x ↦ absurd (hS ▸ x.2 : x.1 ∈ (∅ : Set V)) (Set.notMem_empty _),
      fun y ↦ Fin.elim0 y, fun x ↦ absurd (hS ▸ x.2 : x.1 ∈ (∅ : Set V)) (Set.notMem_empty _),
      fun y ↦ Fin.elim0 y⟩, fun {a} ↦ absurd (hS ▸ a.2 : a.1 ∈ (∅ : Set V)) (Set.notMem_empty _)⟩⟩

private lemma induce_iso_top_one_iff {V : Type*} (H : SimpleGraph V) (S : Set V) :
    Nonempty ((H.induce S) ≃g (⊤ : SimpleGraph (Fin 1))) ↔ ∃! v : V, v ∈ S := by
  classical
  constructor
  · rintro ⟨e⟩
    refine ⟨(e.symm 0).1, (e.symm 0).2, fun w hw ↦ ?_⟩
    have h0 : e ⟨w, hw⟩ = 0 := Subsingleton.elim _ _
    have h1 := congrArg e.symm h0
    rw [e.symm_apply_apply] at h1
    exact congrArg Subtype.val h1
  · rintro ⟨v, hv, huniq⟩
    refine ⟨⟨⟨fun _ ↦ 0, fun _ ↦ ⟨v, hv⟩, fun ⟨w, hw⟩ ↦ Subtype.ext (huniq w hw).symm,
      fun _ ↦ Subsingleton.elim _ _⟩, fun {a b} ↦ ?_⟩⟩
    have ha : a = ⟨v, hv⟩ := Subtype.ext (huniq a.1 a.2)
    have hb : b = ⟨v, hv⟩ := Subtype.ext (huniq b.1 b.2)
    subst ha; subst hb
    simp

private lemma induce_iso_top_two_iff {V : Type*} (H : SimpleGraph V) (S : Set V) :
    Nonempty ((H.induce S) ≃g (⊤ : SimpleGraph (Fin 2))) ↔
      ∃ u v : V, u ≠ v ∧ H.Adj u v ∧ S = {u, v} := by
  classical
  constructor
  · rintro ⟨e⟩
    let u := (e.symm 0).1; let v := (e.symm 1).1
    have huv : u ≠ v := fun h ↦ by
      have hsub : (e.symm 0 : S) = e.symm 1 := Subtype.ext h
      have h01 := e.symm.injective hsub
      exact (by decide : (0 : Fin 2) ≠ 1) h01
    have hadj : H.Adj u v := (e.symm.map_adj_iff).mpr (by decide)
    refine ⟨u, v, huv, hadj, ?_⟩
    ext w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hw
      have hfin : e ⟨w, hw⟩ = 0 ∨ e ⟨w, hw⟩ = 1 := by
        have : (e ⟨w, hw⟩).val < 2 := (e ⟨w, hw⟩).isLt
        omega
      rcases hfin with h' | h'
      · left; exact congrArg Subtype.val (by rw [← h', e.symm_apply_apply] : ⟨w, hw⟩ = e.symm 0)
      · right; exact congrArg Subtype.val (by rw [← h', e.symm_apply_apply] : ⟨w, hw⟩ = e.symm 1)
    · rintro (rfl | rfl)
      · exact (e.symm 0).2
      · exact (e.symm 1).2
  · rintro ⟨u, v, huv, hadj, rfl⟩
    let toF : ↑({u, v} : Set V) → Fin 2 := fun x ↦ if x.1 = u then 0 else 1
    let invF : Fin 2 → ↑({u, v} : Set V) := fun i ↦
      if i = 0 then ⟨u, Set.mem_insert u {v}⟩ else ⟨v, Set.mem_insert_of_mem u rfl⟩
    refine ⟨⟨⟨toF, invF, ?_, ?_⟩, ?_⟩⟩
    · rintro ⟨x, hx⟩
      rcases hx with rfl | rfl
      · simp [toF, invF]
      · simp [toF, invF, huv.symm]
    · intro i
      fin_cases i <;> simp [toF, invF, huv.symm]
    · rintro ⟨a, ha⟩ ⟨b, hb⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [toF, huv.symm, hadj, hadj.symm]

/-- Characterization of `1`-König–Egerváry constant coronas `H ∘ X` for nonempty finite graphs
`H` and `X`: either `H ≃g K_1` and `X` is `1`-König–Egerváry without a perfect matching or
König–Egerváry with a perfect matching, or `H ≃g K_2` and `X` is König–Egerváry with a perfect
matching. -/
theorem isOneKonigEgervary_corona_iff [Fintype V] [Nonempty V] [Fintype U] [Nonempty U]
    (H : SimpleGraph V) (X : SimpleGraph U) :
    IsOneKonigEgervary (H.corona X) ↔
      (Nonempty (H ≃g (⊤ : SimpleGraph (Fin 1))) ∧
          ((IsOneKonigEgervary X ∧ ¬ HasPerfectMatching X) ∨
            (IsKonigEgervary X ∧ HasPerfectMatching X))) ∨
        (Nonempty (H ≃g (⊤ : SimpleGraph (Fin 2))) ∧
          IsKonigEgervary X ∧ HasPerfectMatching X) := by
  classical
  have iso := familyCoronaConstIso H X
  rw [← Iso.isOneKonigEgervary_iff iso, isOneKonigEgervary_familyCorona_iff]
  have hF_const : coronaPerfectSet (fun _ : V ↦ X) =
      if HasPerfectMatching X then Set.univ else ∅ := by
    ext v
    rw [mem_coronaPerfectSet_iff]
    split_ifs with hp'
    · have h2 := (hasPerfectMatching_iff_maxMatchingSize X).mp hp'
      simp [h2]
    · have h2 : 2 * X.maxMatchingSize ≠ Fintype.card U :=
        fun h ↦ hp' ((hasPerfectMatching_iff_maxMatchingSize X).mpr h)
      simp [h2]
  by_cases hp : HasPerfectMatching X
  · have hFuniv : coronaPerfectSet (fun _ : V ↦ X) = Set.univ := by
      rw [hF_const]; split_ifs; rfl
    have hnot0 : ¬ Nonempty ((H.induce (coronaPerfectSet (fun _ : V ↦ X))) ≃g
        (⊤ : SimpleGraph (Fin 0))) := by
      rw [induce_iso_top_zero_iff, hFuniv]
      exact Set.univ_nonempty.ne_empty
    have heqUniv : Nonempty ((H.induce (Set.univ : Set V)) ≃g H) :=
      ⟨⟨⟨Subtype.val, fun v ↦ ⟨v, trivial⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩⟩
    have h1_iff : Nonempty ((H.induce (coronaPerfectSet (fun _ : V ↦ X))) ≃g
        (⊤ : SimpleGraph (Fin 1))) ↔ Nonempty (H ≃g (⊤ : SimpleGraph (Fin 1))) := by
      rw [hFuniv]
      exact ⟨fun ⟨e⟩ ↦ ⟨heqUniv.some.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨heqUniv.some.trans e⟩⟩
    have h2_iff : Nonempty ((H.induce (coronaPerfectSet (fun _ : V ↦ X))) ≃g
        (⊤ : SimpleGraph (Fin 2))) ↔ Nonempty (H ≃g (⊤ : SimpleGraph (Fin 2))) := by
      rw [hFuniv]
      exact ⟨fun ⟨e⟩ ↦ ⟨heqUniv.some.symm.trans e⟩, fun ⟨e⟩ ↦ ⟨heqUniv.some.trans e⟩⟩
    have hall : (∀ _ : V, IsKonigEgervary X) ↔ IsKonigEgervary X :=
      ⟨fun h ↦ h (Classical.arbitrary V), fun h _ ↦ h⟩
    simp only [hnot0, false_and, false_or, h1_iff, h2_iff, hall, hp, not_true_eq_false, and_false,
      and_true]
  · have hFempty : coronaPerfectSet (fun _ : V ↦ X) = ∅ := by
      rw [hF_const]; split_ifs; rfl
    have h0 : Nonempty ((H.induce (coronaPerfectSet (fun _ : V ↦ X))) ≃g
        (⊤ : SimpleGraph (Fin 0))) := by
      rw [induce_iso_top_zero_iff, hFempty]
    have hnot1 : ¬ Nonempty ((H.induce (coronaPerfectSet (fun _ : V ↦ X))) ≃g
        (⊤ : SimpleGraph (Fin 1))) := by
      rw [induce_iso_top_one_iff, hFempty]; rintro ⟨v, hv, -⟩; exact hv
    have hnot2 : ¬ Nonempty ((H.induce (coronaPerfectSet (fun _ : V ↦ X))) ≃g
        (⊤ : SimpleGraph (Fin 2))) := by
      rw [induce_iso_top_two_iff, hFempty]; rintro ⟨u, v, -, -, heq⟩
      have hu : u ∈ (∅ : Set V) := heq ▸ Set.mem_insert u {v}
      exact hu
    have h1H_iff : Nonempty (H ≃g (⊤ : SimpleGraph (Fin 1))) ↔ ∀ u v : V, u = v := by
      constructor
      · rintro ⟨e⟩ u v; exact e.injective (Subsingleton.elim (e u) (e v))
      · intro huniq
        let v₀ := Classical.arbitrary V
        refine ⟨⟨⟨fun _ ↦ 0, fun _ ↦ v₀, fun v ↦ huniq v₀ v, fun _ ↦ Subsingleton.elim _ _⟩,
          fun {a b} ↦ ?_⟩⟩
        rw [huniq a b]; simp
    simp only [h0, true_and, hnot1, false_and, hnot2, or_false]
    constructor
    · rintro ⟨v₀, hv₀, hrest⟩
      left
      refine ⟨h1H_iff.mpr fun u v ↦ ?_, Or.inl ⟨hv₀, hp⟩⟩
      by_cases hu : u = v₀
      · subst hu
        by_contra hne
        have hKEv := hrest v (Ne.symm hne)
        have h1 : konigDeficiency X = 1 :=
          (isOneKonigEgervary_iff_isKKonigEgervary_one X).mp hv₀
        have h0' : konigDeficiency X = 0 := by
          rw [← isKKonigEgervary_iff, ← isKonigEgervary_iff_isKKonigEgervary_zero]; exact hKEv
        omega
      · have hKEu := hrest u hu
        have h1 : konigDeficiency X = 1 :=
          (isOneKonigEgervary_iff_isKKonigEgervary_one X).mp hv₀
        have h0' : konigDeficiency X = 0 := by
          rw [← isKKonigEgervary_iff, ← isKonigEgervary_iff_isKKonigEgervary_zero]; exact hKEu
        omega
    · rintro (⟨h1, ⟨h1KE, _⟩ | ⟨_, hp'⟩⟩ | ⟨_, _, hp'⟩)
      · have hsub := h1H_iff.mp h1
        exact ⟨Classical.arbitrary V, h1KE, fun v hv ↦ absurd (hsub v (Classical.arbitrary V)) hv⟩
      · exact absurd hp' hp
      · exact absurd hp' hp

/-- Classification of `1`-König–Egerváry clique coronas `H ∘ K_n` for a nonempty finite base graph
`H` and `n ≥ 1`: either `H ≃g K_1` and `n ∈ {2, 3}`, or `H ≃g K_2` and `n = 2`. -/
theorem isOneKonigEgervary_corona_top_iff [Fintype V] [Nonempty V] (H : SimpleGraph V)
    (n : ℕ) (hn : 0 < n) :
    IsOneKonigEgervary (H.corona (⊤ : SimpleGraph (Fin n))) ↔
      (Nonempty (H ≃g (⊤ : SimpleGraph (Fin 1))) ∧ (n = 2 ∨ n = 3)) ∨
        (Nonempty (H ≃g (⊤ : SimpleGraph (Fin 2))) ∧ n = 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [isOneKonigEgervary_corona_iff, isKonigEgervary_top_fin_iff_of_pos hn,
    isOneKonigEgervary_top_fin_iff, hasPerfectMatching_iff_maxMatchingSize,
    maxMatchingSize_top, Fintype.card_fin]
  have hcases : (n = 3 ∨ n = 4) ∧ ¬ 2 * (n / 2) = n ↔ n = 3 := by
    constructor
    · rintro ⟨rfl | rfl, h⟩ <;> omega
    · rintro rfl; decide
  have hcases2 : (n = 1 ∨ n = 2) ∧ 2 * (n / 2) = n ↔ n = 2 := by
    constructor
    · rintro ⟨rfl | rfl, h⟩ <;> omega
    · rintro rfl; decide
  rw [hcases, hcases2]
  tauto

/-- `K_1 ∘ K_4` is not `1`-König–Egerváry (since `K_1 ∘ K_4 ≃g K_5` has König deficiency `2`). -/
theorem not_isOneKonigEgervary_K1_K4 :
    ¬ IsOneKonigEgervary ((⊤ : SimpleGraph (Fin 1)).corona (⊤ : SimpleGraph (Fin 4))) := by
  rw [isOneKonigEgervary_corona_top_iff _ 4 (by decide)]
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;> omega

/-- Boundary case `n = 0`: `H ∘ K_0 ≃g H`, so `H ∘ K_0` is `1`-König–Egerváry iff `H` itself is
`1`-König–Egerváry. -/
theorem isOneKonigEgervary_corona_top_zero_iff [Fintype V] (H : SimpleGraph V) :
    IsOneKonigEgervary (H.corona (⊤ : SimpleGraph (Fin 0))) ↔ IsOneKonigEgervary H := by
  have iso : H.corona (⊤ : SimpleGraph (Fin 0)) ≃g H :=
    { toEquiv :=
        { toFun := fun x ↦ match x with
            | .inl v => v
            | .inr (_, i) => Fin.elim0 i
          invFun := Sum.inl
          left_inv := fun x ↦ match x with
            | .inl _ => rfl
            | .inr (_, i) => Fin.elim0 i
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := by
        intro x y
        rcases x with u | ⟨_, i⟩
        · rcases y with v | ⟨_, j⟩
          · simp
          · exact Fin.elim0 j
        · exact Fin.elim0 i }
  exact Iso.isOneKonigEgervary_iff iso

end OneKonigCorona

/-! ### 2. Path-Corona Families and Examples -/

section Examples

private lemma isKonigEgervary_top_one : IsKonigEgervary (⊤ : SimpleGraph (Fin 1)) :=
  (isKonigEgervary_top_fin_iff_of_pos (by decide)).mpr (by omega)

private lemma isOneKonigEgervary_top_three :
    IsOneKonigEgervary (⊤ : SimpleGraph (Fin 3)) :=
  (isOneKonigEgervary_top_fin_iff 3).mpr (Or.inl rfl)

private lemma not_hasPerfectMatching_top_one : ¬ HasPerfectMatching (⊤ : SimpleGraph (Fin 1)) := by
  rw [hasPerfectMatching_iff_maxMatchingSize, maxMatchingSize_top, Fintype.card_fin]; decide

/-- Path-corona family `P_k ∘ {K_2, K_1, ..., K_1}`. -/
def pathCoronaG1 (k : ℕ) : SimpleGraph (Fin k ⊕ Σ i : Fin k, Fin (if i.val = 0 then 2 else 1)) :=
  familyCorona (pathGraph k) (fun _ ↦ ⊤)

/-- Path-corona family `P_k ∘ {K_2, K_2, K_1, ..., K_1}`. -/
def pathCoronaG2 (k : ℕ) : SimpleGraph (Fin k ⊕ Σ i : Fin k, Fin (if i.val < 2 then 2 else 1)) :=
  familyCorona (pathGraph k) (fun _ ↦ ⊤)

/-- Path-corona family `P_k ∘ {K_2, K_1, K_2, K_1, ..., K_1}`. -/
def pathCoronaG3 (k : ℕ) :
    SimpleGraph (Fin k ⊕ Σ i : Fin k, Fin (if i.val = 0 ∨ i.val = 2 then 2 else 1)) :=
  familyCorona (pathGraph k) (fun _ ↦ ⊤)

/-- `G_1 = P_k ∘ {K_2, K_1, ..., K_1}` (`k ≥ 3`) has `F = {0}` (`H[F] ≃g K_1`) and is
`1`-König–Egerváry. -/
theorem isOneKonigEgervary_pathCoronaG1 (k : ℕ) (hk : 3 ≤ k) :
    Nonempty (((pathGraph k).induce (coronaPerfectSet
        (fun i : Fin k ↦ (⊤ : SimpleGraph (Fin (if i.val = 0 then 2 else 1)))))) ≃g
        (⊤ : SimpleGraph (Fin 1))) ∧
      IsOneKonigEgervary (pathCoronaG1 k) := by
  let W : Fin k → Type := fun i ↦ Fin (if i.val = 0 then 2 else 1)
  let X : ∀ i, SimpleGraph (W i) := fun _ ↦ ⊤
  have hne : ∀ i : Fin k, Nonempty (W i) := fun i ↦ ⟨⟨0, by split_ifs <;> omega⟩⟩
  have hF : coronaPerfectSet X = {(⟨0, by omega⟩ : Fin k)} := by
    ext i
    rw [mem_coronaPerfectSet_iff, Set.mem_singleton_iff]
    change 2 * (⊤ : SimpleGraph (Fin (if i.val = 0 then 2 else 1))).maxMatchingSize =
      Fintype.card (Fin (if i.val = 0 then 2 else 1)) ↔ _
    rw [maxMatchingSize_top, Fintype.card_fin]
    split_ifs with hi
    · simp [Fin.ext_iff, hi]
    · simp [Fin.ext_iff, hi]
  have hF_iso : Nonempty (((pathGraph k).induce (coronaPerfectSet X)) ≃g
      (⊤ : SimpleGraph (Fin 1))) := by
    rw [induce_iso_top_one_iff, hF]; exact ⟨⟨0, by omega⟩, rfl, fun _ hy ↦ hy⟩
  refine ⟨hF_iso, ?_⟩
  change IsOneKonigEgervary (familyCorona (pathGraph k) X)
  rw [isOneKonigEgervary_familyCorona_iff]
  right; left
  refine ⟨hF_iso, fun i ↦ ?_⟩
  change IsKonigEgervary (⊤ : SimpleGraph (Fin (if i.val = 0 then 2 else 1)))
  rw [isKonigEgervary_top_fin_iff_of_pos (by split_ifs <;> omega)]
  split_ifs <;> omega

/-- `G_2 = P_k ∘ {K_2, K_2, K_1, ..., K_1}` (`k ≥ 3`) has `F = {0, 1}` (`H[F] ≃g K_2`) and is
`1`-König–Egerváry. -/
theorem isOneKonigEgervary_pathCoronaG2 (k : ℕ) (hk : 3 ≤ k) :
    Nonempty (((pathGraph k).induce (coronaPerfectSet
        (fun i : Fin k ↦ (⊤ : SimpleGraph (Fin (if i.val < 2 then 2 else 1)))))) ≃g
        (⊤ : SimpleGraph (Fin 2))) ∧
      IsOneKonigEgervary (pathCoronaG2 k) := by
  let W : Fin k → Type := fun i ↦ Fin (if i.val < 2 then 2 else 1)
  let X : ∀ i, SimpleGraph (W i) := fun _ ↦ ⊤
  have hne : ∀ i : Fin k, Nonempty (W i) := fun i ↦ ⟨⟨0, by split_ifs <;> omega⟩⟩
  let v₀ : Fin k := ⟨0, by omega⟩; let v₁ : Fin k := ⟨1, by omega⟩
  have hF : coronaPerfectSet X = {v₀, v₁} := by
    ext i
    rw [mem_coronaPerfectSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    change 2 * (⊤ : SimpleGraph (Fin (if i.val < 2 then 2 else 1))).maxMatchingSize =
      Fintype.card (Fin (if i.val < 2 then 2 else 1)) ↔ _
    rw [maxMatchingSize_top, Fintype.card_fin]
    split_ifs with hi
    · have : i.val = 0 ∨ i.val = 1 := by omega
      rcases this with h | h <;> simp [v₀, v₁, Fin.ext_iff, h]
    · simp [v₀, v₁, Fin.ext_iff]; omega
  have hF_iso : Nonempty (((pathGraph k).induce (coronaPerfectSet X)) ≃g
      (⊤ : SimpleGraph (Fin 2))) := by
    rw [induce_iso_top_two_iff]
    exact ⟨v₀, v₁, by simp [v₀, v₁, Fin.ext_iff], pathGraph_adj.mpr (Or.inl rfl), hF⟩
  refine ⟨hF_iso, ?_⟩
  change IsOneKonigEgervary (familyCorona (pathGraph k) X)
  rw [isOneKonigEgervary_familyCorona_iff]
  right; right
  refine ⟨hF_iso, fun i ↦ ?_⟩
  change IsKonigEgervary (⊤ : SimpleGraph (Fin (if i.val < 2 then 2 else 1)))
  rw [isKonigEgervary_top_fin_iff_of_pos (by split_ifs <;> omega)]
  split_ifs <;> omega

/-- `G_3 = P_k ∘ {K_2, K_1, K_2, K_1, ..., K_1}` (`k ≥ 3`) has `F = {0, 2}` (`H[F] ≃g 2K_1`) and is
not `1`-König–Egerváry. -/
theorem not_isOneKonigEgervary_pathCoronaG3 (k : ℕ) (hk : 3 ≤ k) :
    Nonempty (((pathGraph k).induce (coronaPerfectSet
        (fun i : Fin k ↦ (⊤ : SimpleGraph (Fin (if i.val = 0 ∨ i.val = 2 then 2 else 1)))))) ≃g
        (⊥ : SimpleGraph (Fin 2))) ∧
      ¬ IsOneKonigEgervary (pathCoronaG3 k) := by
  let W : Fin k → Type := fun i ↦ Fin (if i.val = 0 ∨ i.val = 2 then 2 else 1)
  let X : ∀ i, SimpleGraph (W i) := fun _ ↦ ⊤
  have hne : ∀ i : Fin k, Nonempty (W i) := fun i ↦ ⟨⟨0, by split_ifs <;> omega⟩⟩
  let v₀ : Fin k := ⟨0, by omega⟩; let v₂ : Fin k := ⟨2, by omega⟩
  have hF : coronaPerfectSet X = {v₀, v₂} := by
    ext i
    rw [mem_coronaPerfectSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    change 2 * (⊤ : SimpleGraph (Fin (if i.val = 0 ∨ i.val = 2 then 2 else 1))).maxMatchingSize =
      Fintype.card (Fin (if i.val = 0 ∨ i.val = 2 then 2 else 1)) ↔ _
    rw [maxMatchingSize_top, Fintype.card_fin]
    split_ifs with hi
    · rcases hi with h | h <;> simp [v₀, v₂, Fin.ext_iff, h]
    · simp only [not_or] at hi
      simp [v₀, v₂, Fin.ext_iff, hi.1, hi.2]
  have h02 : v₀ ≠ v₂ := by simp [v₀, v₂, Fin.ext_iff]
  have hnadj : ¬ (pathGraph k).Adj v₀ v₂ := by rw [pathGraph_adj]; simp [v₀, v₂]
  have hF_iso : Nonempty (((pathGraph k).induce (coronaPerfectSet X)) ≃g
      (⊥ : SimpleGraph (Fin 2))) := by
    let toF : ↑(coronaPerfectSet X) → Fin 2 := fun x ↦ if x.1 = v₀ then 0 else 1
    let invF : Fin 2 → ↑(coronaPerfectSet X) := fun i ↦
      if i = 0 then ⟨v₀, hF ▸ Set.mem_insert v₀ {v₂}⟩
      else ⟨v₂, hF ▸ Set.mem_insert_of_mem v₀ rfl⟩
    refine ⟨⟨⟨toF, invF, ?_, ?_⟩, ?_⟩⟩
    · rintro ⟨x, hx⟩
      rw [hF] at hx
      rcases hx with rfl | rfl
      · simp [toF, invF]
      · simp [toF, invF, h02.symm]
    · intro i; fin_cases i <;> simp [toF, invF, h02.symm]
    · rintro ⟨a, ha⟩ ⟨b, hb⟩
      rw [hF] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · simp [toF]
      · simp [toF, h02.symm, hnadj]
      · simp [toF, h02.symm, show ¬ (pathGraph k).Adj v₂ v₀ from fun h ↦ hnadj h.symm]
      · simp [toF]
  refine ⟨hF_iso, ?_⟩
  change ¬ IsOneKonigEgervary (familyCorona (pathGraph k) X)
  rw [isOneKonigEgervary_familyCorona_iff]
  rintro (⟨h0, -⟩ | ⟨h1, -⟩ | ⟨h2, -⟩)
  · rw [induce_iso_top_zero_iff, hF] at h0
    have : v₀ ∈ (∅ : Set (Fin k)) := h0 ▸ Set.mem_insert v₀ {v₂}
    exact this
  · rw [induce_iso_top_one_iff, hF] at h1
    obtain ⟨w, -, hwuniq⟩ := h1
    have h02' : v₀ = v₂ := (hwuniq v₀ (Set.mem_insert _ _)).trans
      (hwuniq v₂ (Set.mem_insert_of_mem _ rfl)).symm
    have : (0 : ℕ) = 2 := congrArg Fin.val h02'
    omega
  · rw [induce_iso_top_two_iff, hF] at h2
    obtain ⟨u, v, huv, hadj, heq⟩ := h2
    have hu : u = v₀ ∨ u = v₂ := by
      have : u ∈ ({v₀, v₂} : Set (Fin k)) := heq ▸ Set.mem_insert u {v}
      exact this
    have hv : v = v₀ ∨ v = v₂ := by
      have : v ∈ ({v₀, v₂} : Set (Fin k)) := heq ▸ Set.mem_insert_of_mem u rfl
      exact this
    rw [pathGraph_adj] at hadj
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv rfl
    · rcases hadj with h | h <;> simp [v₀, v₂] at h
    · rcases hadj with h | h <;> simp [v₀, v₂] at h
    · exact huv rfl

/-- Post-branching counterexample `K_2 ∘ {K_4, K_2}`: although `coronaPerfectSet = {0, 1}`
induces `K_2`, it is not `1`-König–Egerváry because `K_4` is not König–Egerváry. -/
theorem not_isOneKonigEgervary_K2_K4_K2 :
    Nonempty (((⊤ : SimpleGraph (Fin 2)).induce (coronaPerfectSet
        (fun i : Fin 2 ↦ (⊤ : SimpleGraph (Fin (if i = 0 then 4 else 2)))))) ≃g
        (⊤ : SimpleGraph (Fin 2))) ∧
      ¬ IsOneKonigEgervary (familyCorona (⊤ : SimpleGraph (Fin 2))
        (fun i : Fin 2 ↦ (⊤ : SimpleGraph (Fin (if i = 0 then 4 else 2))))) := by
  let W : Fin 2 → Type := fun i ↦ Fin (if i = 0 then 4 else 2)
  let X : ∀ i, SimpleGraph (W i) := fun _ ↦ ⊤
  have hne : ∀ i : Fin 2, Nonempty (W i) := fun i ↦ ⟨⟨0, by fin_cases i <;> decide⟩⟩
  have hnotKE0 : ¬ IsKonigEgervary (X 0) := by
    change ¬ IsKonigEgervary (⊤ : SimpleGraph (Fin 4))
    rw [isKonigEgervary_top_fin_iff_of_pos (by decide)]; decide
  have hF : coronaPerfectSet X = Set.univ := by
    ext i; rw [mem_coronaPerfectSet_iff]
    fin_cases i
    · change 2 * (⊤ : SimpleGraph (Fin 4)).maxMatchingSize = Fintype.card (Fin 4) ↔ _
      rw [maxMatchingSize_top, Fintype.card_fin]; decide
    · change 2 * (⊤ : SimpleGraph (Fin 2)).maxMatchingSize = Fintype.card (Fin 2) ↔ _
      rw [maxMatchingSize_top, Fintype.card_fin]; decide
  have hF_iso : Nonempty (((⊤ : SimpleGraph (Fin 2)).induce (coronaPerfectSet X)) ≃g
      (⊤ : SimpleGraph (Fin 2))) := by
    rw [induce_iso_top_two_iff]
    refine ⟨0, 1, by decide, by decide, ?_⟩
    ext x; fin_cases x <;> simp [hF]
  refine ⟨hF_iso, ?_⟩
  rw [isOneKonigEgervary_familyCorona_iff]
  rintro (⟨h0, -⟩ | ⟨h1, hKE⟩ | ⟨h2, hKE⟩)
  · rw [induce_iso_top_zero_iff, hF] at h0
    exact Set.univ_nonempty.ne_empty h0
  · exact hnotKE0 (hKE 0)
  · exact hnotKE0 (hKE 0)

/-- `K_2 ∘ {K_3, K_1}` is `1`-König–Egerváry. -/
theorem isOneKonigEgervary_K2_K3_K1 :
    IsOneKonigEgervary (familyCorona (⊤ : SimpleGraph (Fin 2))
      (fun i : Fin 2 ↦ (⊤ : SimpleGraph (Fin (if i = 0 then 3 else 1))))) := by
  let W : Fin 2 → Type := fun i ↦ Fin (if i = 0 then 3 else 1)
  let X : ∀ i, SimpleGraph (W i) := fun _ ↦ ⊤
  have hne : ∀ i : Fin 2, Nonempty (W i) := fun i ↦ ⟨⟨0, by fin_cases i <;> decide⟩⟩
  rw [isOneKonigEgervary_familyCorona_iff]
  left
  have hF : coronaPerfectSet X = ∅ := by
    rw [coronaPerfectSet_eq_empty_iff]; intro i
    fin_cases i
    · change ¬ HasPerfectMatching (⊤ : SimpleGraph (Fin 3))
      rw [hasPerfectMatching_iff_maxMatchingSize, maxMatchingSize_top, Fintype.card_fin]; decide
    · exact not_hasPerfectMatching_top_one
  refine ⟨(induce_iso_top_zero_iff _ _).mpr hF, 0, isOneKonigEgervary_top_three, fun i hi ↦ ?_⟩
  fin_cases i
  · exact (hi rfl).elim
  · exact isKonigEgervary_top_one

/-- `P_3 ∘ {K_3, K_1, K_1}` is `1`-König–Egerváry. -/
theorem isOneKonigEgervary_P3_K3_K1_K1 :
    IsOneKonigEgervary (familyCorona (pathGraph 3)
      (fun i : Fin 3 ↦ (⊤ : SimpleGraph (Fin (if i = 0 then 3 else 1))))) := by
  let W : Fin 3 → Type := fun i ↦ Fin (if i = 0 then 3 else 1)
  let X : ∀ i, SimpleGraph (W i) := fun _ ↦ ⊤
  have hne : ∀ i : Fin 3, Nonempty (W i) := fun i ↦ ⟨⟨0, by fin_cases i <;> decide⟩⟩
  rw [isOneKonigEgervary_familyCorona_iff]
  left
  have hF : coronaPerfectSet X = ∅ := by
    rw [coronaPerfectSet_eq_empty_iff]; intro i
    fin_cases i
    · change ¬ HasPerfectMatching (⊤ : SimpleGraph (Fin 3))
      rw [hasPerfectMatching_iff_maxMatchingSize, maxMatchingSize_top, Fintype.card_fin]; decide
    · exact not_hasPerfectMatching_top_one
    · exact not_hasPerfectMatching_top_one
  refine ⟨(induce_iso_top_zero_iff _ _).mpr hF, 0, isOneKonigEgervary_top_three, fun i hi ↦ ?_⟩
  fin_cases i
  · exact (hi rfl).elim
  · exact isKonigEgervary_top_one
  · exact isKonigEgervary_top_one

/-- `P_3 ∘ {K_1, K_3, K_1}` is `1`-König–Egerváry. -/
theorem isOneKonigEgervary_P3_K1_K3_K1 :
    IsOneKonigEgervary (familyCorona (pathGraph 3)
      (fun i : Fin 3 ↦ (⊤ : SimpleGraph (Fin (if i = 1 then 3 else 1))))) := by
  let W : Fin 3 → Type := fun i ↦ Fin (if i = 1 then 3 else 1)
  let X : ∀ i, SimpleGraph (W i) := fun _ ↦ ⊤
  have hne : ∀ i : Fin 3, Nonempty (W i) := fun i ↦ ⟨⟨0, by fin_cases i <;> decide⟩⟩
  rw [isOneKonigEgervary_familyCorona_iff]
  left
  have hF : coronaPerfectSet X = ∅ := by
    rw [coronaPerfectSet_eq_empty_iff]; intro i
    fin_cases i
    · exact not_hasPerfectMatching_top_one
    · change ¬ HasPerfectMatching (⊤ : SimpleGraph (Fin 3))
      rw [hasPerfectMatching_iff_maxMatchingSize, maxMatchingSize_top, Fintype.card_fin]; decide
    · exact not_hasPerfectMatching_top_one
  refine ⟨(induce_iso_top_zero_iff _ _).mpr hF, 1, isOneKonigEgervary_top_three, fun i hi ↦ ?_⟩
  fin_cases i
  · exact isKonigEgervary_top_one
  · exact (hi rfl).elim
  · exact isKonigEgervary_top_one

/-- Counterexample showing that a `1`-König–Egerváry family corona can have `F = ∅`
(`H[F] ≃g K_0`, neither `K_1` nor `K_2`) and a non-König–Egerváry fiber: `P_3 ∘ {K_3, K_1, K_1}`
is `1`-König–Egerváry with empty `coronaPerfectSet` and `¬ IsKonigEgervary (X 0)`. -/
theorem erratum_th8_proof_case0_counterexample :
    let X : ∀ i : Fin 3, SimpleGraph (Fin (if i = 0 then 3 else 1)) := fun _ ↦ ⊤
    IsOneKonigEgervary (familyCorona (pathGraph 3) X) ∧
      coronaPerfectSet X = ∅ ∧ ¬ IsKonigEgervary (X 0) := by
  refine ⟨isOneKonigEgervary_P3_K3_K1_K1, ?_, ?_⟩
  · rw [coronaPerfectSet_eq_empty_iff]; intro i
    fin_cases i
    · change ¬ HasPerfectMatching (⊤ : SimpleGraph (Fin 3))
      rw [hasPerfectMatching_iff_maxMatchingSize, maxMatchingSize_top, Fintype.card_fin]; decide
    · exact not_hasPerfectMatching_top_one
    · exact not_hasPerfectMatching_top_one
  · change ¬ IsKonigEgervary (⊤ : SimpleGraph (Fin 3))
    rw [isKonigEgervary_top_fin_iff_of_pos (by decide)]; decide

/-- Counterexample showing that `K_1 ∘ X` can be `1`-König–Egerváry without `X ≃g K_3` and
without `X` having a perfect matching: the 7-vertex `1`-König–Egerváry graph `fig1G1` satisfies
`IsOneKonigEgervary (K_1 ∘ fig1G1)`, `¬ HasPerfectMatching fig1G1`, and
`IsEmpty (fig1G1 ≃g K_3)`. -/
theorem erratum_cor211_proof_counterexample :
    IsOneKonigEgervary ((⊤ : SimpleGraph Unit).corona fig1G1) ∧
      ¬ HasPerfectMatching fig1G1 ∧
      IsEmpty (fig1G1 ≃g (⊤ : SimpleGraph (Fin 3))) := by
  have hnoPM : ¬ HasPerfectMatching fig1G1 := by
    rw [hasPerfectMatching_iff_maxMatchingSize, Fintype.card_fin]; omega
  refine ⟨?_, hnoPM, ⟨fun e ↦ by have hc := e.card_eq; simp at hc⟩⟩
  rw [isOneKonigEgervary_corona_iff]
  left
  exact ⟨⟨Iso.completeGraph ⟨fun _ ↦ 0, fun _ ↦ (), fun _ ↦ rfl, fun _ ↦ Subsingleton.elim _ _⟩⟩,
    Or.inl ⟨isOneKonigEgervary_fig1G1, hnoPM⟩⟩

private lemma maxMatchingSize_pathGraph_three : (pathGraph 3).maxMatchingSize = 1 := by
  refine le_antisymm ?_ ?_
  · have h := (pathGraph 3).two_mul_maxMatchingSize_le_card; simp at h; omega
  · have hM : (pathGraph 3).IsMatchingSet (({s((0 : Fin 3), 1)} : Finset _) : Set _) := by
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at he
        subst he; decide
      · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at he₁ he₂
        subst he₁; subst he₂; exact absurd rfl hne
    simpa using hM.card_le_maxMatchingSize

private lemma maxMatchingSize_pathGraph_four : (pathGraph 4).maxMatchingSize = 2 := by
  refine le_antisymm ?_ ?_
  · have h := (pathGraph 4).two_mul_maxMatchingSize_le_card; simp at h; omega
  · let M : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
    have hM : (pathGraph 4).IsMatchingSet (M : Set _) := by
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      · simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he
        rcases he with rfl | rfl <;> decide
      · simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he₁ he₂
        rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
        · exact absurd rfl hne
        · rw [Set.disjoint_left]; intro x hx₁ hx₂
          simp only [SetLike.mem_coe, Sym2.mem_iff] at hx₁ hx₂
          rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> cases h
        · rw [Set.disjoint_left]; intro x hx₁ hx₂
          simp only [SetLike.mem_coe, Sym2.mem_iff] at hx₁ hx₂
          rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> cases h
        · exact absurd rfl hne
    simpa [M] using hM.card_le_maxMatchingSize

private lemma indepNum_pathGraph_three : (pathGraph 3).indepNum = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := (pathGraph 3).maximumIndepSet_exists
    rw [← (pathGraph 3).maximumIndepSet_card_eq_indepNum S hS]
    have h01 : ¬ ((0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S) :=
      fun ⟨a, b⟩ ↦ hS.isIndepSet a b (by decide) (by decide)
    by_cases h2 : (2 : Fin 3) ∈ S
    · have h1not : (1 : Fin 3) ∉ S := fun h1 ↦ hS.isIndepSet h1 h2 (by decide) (by decide)
      have hsub : S ⊆ {0, 2} := fun x hx ↦ by fin_cases x <;> simp_all
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : S ⊆ {0, 1} := fun x hx ↦ by fin_cases x <;> simp_all
      have : S.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        have hx' := hsub hx; have hy' := hsub hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
        rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
        · rfl
        · exact absurd ⟨hx, hy⟩ h01
        · exact absurd ⟨hy, hx⟩ h01
        · rfl
      omega
  · have hS : (pathGraph 3).IsIndepSet (({0, 2} : Finset (Fin 3)) : Set _) := by
      intro a ha b hb hab hadj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact hab rfl | (revert hadj; decide)
    simpa using hS.card_le_indepNum

/-- `P_4 ∘ K_2` is `2`-König–Egerváry (`n = 12, α = 4, μ = 6`). -/
theorem isTwoKonigEgervary_P4_K2 :
    IsKKonigEgervary ((pathGraph 4).corona (⊤ : SimpleGraph (Fin 2))) 2 := by
  have iso := familyCoronaConstIso (pathGraph 4) (⊤ : SimpleGraph (Fin 2))
  rw [← Iso.isKKonigEgervary_iff iso, isKKonigEgervary_iff, konigDeficiency_def]
  have hind : (familyCorona (pathGraph 4) (fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 2)))).indepNum =
      4 := by
    rw [indepNum_familyCorona, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      indepNum_top]
    simp
  have hmu :
      (familyCorona (pathGraph 4) (fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 2)))).maxMatchingSize =
        6 := by
    rw [maxMatchingSize_familyCorona]
    have hF : coronaPerfectSet (fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 2))) = Set.univ := by
      ext v; simp [mem_coronaPerfectSet_iff, maxMatchingSize_top]
    have hbase : ((pathGraph 4).induce
        (coronaPerfectSet (fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 2))))).maxMatchingSize = 2 := by
      have he : (pathGraph 4).induce
          (coronaPerfectSet (fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 2)))) ≃g pathGraph 4 :=
        { toEquiv :=
            { toFun := Subtype.val
              invFun := fun v ↦ ⟨v, hF ▸ trivial⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          map_rel_iff' := Iff.rfl }
      rw [maxMatchingSize_congr he, maxMatchingSize_pathGraph_four]
    have hcone : (coneGraph (⊤ : SimpleGraph (Fin 2))).maxMatchingSize = 1 := by
      rw [maxMatchingSize_coneGraph_eq_of_two_mul_eq
          (by rw [maxMatchingSize_top, Fintype.card_fin]),
        maxMatchingSize_top, Fintype.card_fin]
    rw [hbase, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hcone]
  rw [hind, hmu, card_familyCorona_verts, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Fintype.card_fin]

/-- Fiber graph `{K_2, K_2, K_2, P_3}` over `Fin 4`. -/
def fiberK2P3 : ∀ i : Fin 4, SimpleGraph (Fin (if i = 3 then 3 else 2))
  | 0 => ⊤
  | 1 => ⊤
  | 2 => ⊤
  | 3 => pathGraph 3

/-- `P_4 ∘ {K_2, K_2, K_2, P_3}` is `2`-König–Egerváry (`n = 13, α = 5, μ = 6`). -/
theorem isTwoKonigEgervary_P4_K2_P3 :
    IsKKonigEgervary (familyCorona (pathGraph 4) fiberK2P3) 2 := by
  have hne : ∀ i : Fin 4, Nonempty (Fin (if i = 3 then 3 else 2)) :=
    fun i ↦ ⟨⟨0, by fin_cases i <;> decide⟩⟩
  rw [isKKonigEgervary_iff, konigDeficiency_def]
  have hind : (familyCorona (pathGraph 4) fiberK2P3).indepNum = 5 := by
    rw [indepNum_familyCorona, Fin.sum_univ_four]
    change (⊤ : SimpleGraph (Fin 2)).indepNum + (⊤ : SimpleGraph (Fin 2)).indepNum +
        (⊤ : SimpleGraph (Fin 2)).indepNum + (pathGraph 3).indepNum = 5
    rw [indepNum_top, indepNum_pathGraph_three]
    simp
  have hmu : (familyCorona (pathGraph 4) fiberK2P3).maxMatchingSize = 6 := by
    rw [maxMatchingSize_familyCorona, Fin.sum_univ_four]
    have hF : coronaPerfectSet fiberK2P3 = {0, 1, 2} := by
      ext i; rw [mem_coronaPerfectSet_iff]; fin_cases i
      · change 2 * (⊤ : SimpleGraph (Fin 2)).maxMatchingSize = Fintype.card (Fin 2) ↔ _
        rw [maxMatchingSize_top, Fintype.card_fin]; decide
      · change 2 * (⊤ : SimpleGraph (Fin 2)).maxMatchingSize = Fintype.card (Fin 2) ↔ _
        rw [maxMatchingSize_top, Fintype.card_fin]; decide
      · change 2 * (⊤ : SimpleGraph (Fin 2)).maxMatchingSize = Fintype.card (Fin 2) ↔ _
        rw [maxMatchingSize_top, Fintype.card_fin]; decide
      · change 2 * (pathGraph 3).maxMatchingSize = Fintype.card (Fin 3) ↔ _
        rw [maxMatchingSize_pathGraph_three, Fintype.card_fin]; decide
    have hbase : ((pathGraph 4).induce (coronaPerfectSet fiberK2P3)).maxMatchingSize = 1 := by
      refine le_antisymm ?_ ?_
      · have hle :=
          ((pathGraph 4).induce (coronaPerfectSet fiberK2P3)).two_mul_maxMatchingSize_le_card
        have hcard : Fintype.card ↑(coronaPerfectSet fiberK2P3) = 3 := by
          let e : ↑(coronaPerfectSet fiberK2P3) ≃ Fin 3 :=
            { toFun := fun ⟨x, _⟩ ↦
                if x = 0 then 0 else if x = 1 then 1 else 2
              invFun := fun j ↦ match j with
                | 0 => ⟨0, by rw [hF]; simp⟩
                | 1 => ⟨1, by rw [hF]; simp⟩
                | 2 => ⟨2, by rw [hF]; simp⟩
              left_inv := fun ⟨x, hx⟩ ↦ by
                rw [hF] at hx
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
                rcases hx with rfl | rfl | rfl <;> rfl
              right_inv := fun j ↦ by fin_cases j <;> rfl }
          simpa using Fintype.card_congr e
        omega
      · let e0 : Sym2 ↑(coronaPerfectSet fiberK2P3) :=
          s(⟨0, by rw [hF]; simp⟩, ⟨1, by rw [hF]; simp⟩)
        have hm : ((pathGraph 4).induce (coronaPerfectSet fiberK2P3)).IsMatchingSet
            (({e0} : Finset _) : Set _) := by
          refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
          · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at he
            subst he; change (pathGraph 4).Adj 0 1; decide
          · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at he₁ he₂
            subst he₁; subst he₂; exact absurd rfl hne
        simpa using hm.card_le_maxMatchingSize
    have h0 : (coneGraph (fiberK2P3 0)).maxMatchingSize = 1 := by
      change (coneGraph (⊤ : SimpleGraph (Fin 2))).maxMatchingSize = 1
      rw [maxMatchingSize_coneGraph_eq_of_two_mul_eq
          (by rw [maxMatchingSize_top, Fintype.card_fin]),
        maxMatchingSize_top]
      decide
    have h3 : (coneGraph (fiberK2P3 3)).maxMatchingSize = 2 := by
      change (coneGraph (pathGraph 3)).maxMatchingSize = 2
      rw [maxMatchingSize_coneGraph_of_lt, maxMatchingSize_pathGraph_three]
      rw [maxMatchingSize_pathGraph_three, Fintype.card_fin]
      decide
    change ((pathGraph 4).induce (coronaPerfectSet fiberK2P3)).maxMatchingSize +
        ((coneGraph (fiberK2P3 0)).maxMatchingSize +
          (coneGraph (fiberK2P3 0)).maxMatchingSize +
          (coneGraph (fiberK2P3 0)).maxMatchingSize +
          (coneGraph (fiberK2P3 3)).maxMatchingSize) = 6
    rw [hbase, h0, h3]
  have hcard : Fintype.card (Fin 4 ⊕ Σ i : Fin 4, Fin (if i = 3 then 3 else 2)) = 13 := by
    rw [card_familyCorona_verts, Fintype.card_fin, Fin.sum_univ_four]
    simp only [Fintype.card_fin]
    decide
  omega

/-- Complete-graph cone identities (`K_1 ∘ K_m ≃g K_{m+1}`): `K_1 ∘ K_4` and `K_1 ∘ K_5` are
`2`-König–Egerváry, `K_1 ∘ K_6` and `K_1 ∘ K_7` are `3`-König–Egerváry, and `K_1 ∘ K_8` and
`K_1 ∘ K_9` are `4`-König–Egerváry. -/
theorem isKKonigEgervary_section3_cliques :
    IsKKonigEgervary ((⊤ : SimpleGraph Unit).corona (⊤ : SimpleGraph (Fin 4))) 2 ∧
      IsKKonigEgervary ((⊤ : SimpleGraph Unit).corona (⊤ : SimpleGraph (Fin 5))) 2 ∧
      IsKKonigEgervary ((⊤ : SimpleGraph Unit).corona (⊤ : SimpleGraph (Fin 6))) 3 ∧
      IsKKonigEgervary ((⊤ : SimpleGraph Unit).corona (⊤ : SimpleGraph (Fin 7))) 3 ∧
      IsKKonigEgervary ((⊤ : SimpleGraph Unit).corona (⊤ : SimpleGraph (Fin 8))) 4 ∧
      IsKKonigEgervary ((⊤ : SimpleGraph Unit).corona (⊤ : SimpleGraph (Fin 9))) 4 := by
  have iso : ∀ m : ℕ, ((⊤ : SimpleGraph Unit).corona (⊤ : SimpleGraph (Fin m))) ≃g
      (⊤ : SimpleGraph (Fin (m + 1))) := fun m ↦
    { toEquiv :=
        { toFun := fun x ↦ match x with
            | .inl _ => ⟨m, Nat.lt_succ_self m⟩
            | .inr (_, i) => Fin.castSucc i
          invFun := fun j ↦
            if h : j.val < m then Sum.inr ((), ⟨j.val, h⟩) else Sum.inl ()
          left_inv := fun x ↦ match x with
            | .inl () => by simp
            | .inr ((), i) => by simp
          right_inv := fun j ↦ by
            by_cases h : j.val < m
            · simp [h]
            · have hj : j.val = m := by omega
              simp [Fin.ext_iff, hj] }
      map_rel_iff' := by
        intro x y
        rcases x with ⟨⟩ | ⟨⟨⟩, i⟩ <;> rcases y with ⟨⟩ | ⟨⟨⟩, j⟩
        · simp
        · simp [Fin.ext_iff, Nat.ne_of_gt j.isLt]
        · simp [Fin.ext_iff, Nat.ne_of_lt i.isLt]
        · simp [Fin.ext_iff] }
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [Iso.isKKonigEgervary_iff (iso _), isKKonigEgervary_iff, konigDeficiency_top_fin]

end Examples

end Papers.arxiv_2411_12863
