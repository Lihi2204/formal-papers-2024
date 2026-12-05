module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07214.ExactWalks

/-!
# Exact Distance, Exact Diameter, and Matrix Power Walk Counting

Formalizes Subsections 5.3--5.4 of R. Vishnupriya and R. Rajkumar,
"New matrices for spectral hypergraph theory, I" (`arXiv:2411.07214v1`), over `MultiHypergraph V E`:

1. **Exact connectedness, distance, semi-metric, and exact diameter**: `IsExactlyConnected`,
   `exactDist`, `exactDist_symm`, `exactDist_eq_zero_iff`, `exists_exactDist_not_triangle` (finite
   simple `Fin 7` witness), `exactDiam`, and `exactDiam_le_diam_assocGraph`.
2. **Walk counting and linear independence of unified matrix powers**:
   `unifiedMatrix_pow_apply_eq_card_exactWalk` (Lemma 5.2),
   `linearIndependent_pow_unifiedMatrix_of_exactDist` (Lemma 5.3), and the distinct-eigenvalue
   diameter bound `exactDiam_le_card_distinct_unifiedEigenvalues_sub_one` (Theorem 5.1).

All results are proved under standard Lean axioms.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`), Section 5 (`\label{sec5}`,
  lines 342--387): Subsections 5.3--5.4, Lemmas 5.2--5.3, and Theorem 5.1.

## Formalization Notes

None for Subsections 5.3--5.4.
-/

@[expose] public section

open scoped Finset BigOperators Matrix Polynomial

namespace Papers.arxiv_2411_07214

/-! ### Subsection 5.3: Exact connectedness, exact distance, semi-metric, and exact diameter -/

section ExactMetricAndDiameter

variable {V E : Type*}

/-- A multi-hypergraph `H` is *exactly connected* if every pair of distinct vertices
`u, v ∈ H.verts` belong to parts `S, S' : unifiedIndex H` joined by an exact path of positive
length in `H`. -/
def IsExactlyConnected (H : MultiHypergraph V E) : Prop :=
  ∀ ⦃u⦄, u ∈ H.verts → ∀ ⦃v⦄, v ∈ H.verts → u ≠ v →
    ∃ (S S' : unifiedIndex H) (w : ExactWalk H S S'),
      u ∈ S.1 ∧ v ∈ S'.1 ∧ 1 ≤ w.length ∧ w.IsExactPath

lemma isExactlyConnected_def (H : MultiHypergraph V E) :
    IsExactlyConnected H = ∀ ⦃u⦄, u ∈ H.verts → ∀ ⦃v⦄, v ∈ H.verts → u ≠ v →
      ∃ (S S' : unifiedIndex H) (w : ExactWalk H S S'),
        u ∈ S.1 ∧ v ∈ S'.1 ∧ 1 ≤ w.length ∧ w.IsExactPath := rfl

/-- The *exact distance* $ed_H(u, v)$ in `ℕ∞`: `0` if `u = v`, and otherwise the minimum length of
a positive-length exact path joining `S, S' : unifiedIndex H` with `u ∈ S` and `v ∈ S'` (`⊤` if
none exists). -/
noncomputable def exactDist (H : MultiHypergraph V E) (u v : V) : ℕ∞ :=
  @ite _ (u = v) (Classical.dec _) 0
    (⨅ (S : unifiedIndex H) (S' : unifiedIndex H) (w : ExactWalk H S S')
      (_ : u ∈ S.1) (_ : v ∈ S'.1) (_ : 1 ≤ w.length) (_ : w.IsExactPath), (w.length : ℕ∞))

lemma exactDist_def (H : MultiHypergraph V E) (u v : V) :
    exactDist H u v = @ite _ (u = v) (Classical.dec _) 0
      (⨅ (S : unifiedIndex H) (S' : unifiedIndex H) (w : ExactWalk H S S')
        (_ : u ∈ S.1) (_ : v ∈ S'.1) (_ : 1 ≤ w.length) (_ : w.IsExactPath), (w.length : ℕ∞)) := rfl

@[simp, grind =] theorem exactDist_self (H : MultiHypergraph V E) (u : V) :
    exactDist H u u = 0 := by
  classical rw [exactDist_def, Subsingleton.elim (Classical.dec _) inferInstance]; simp

theorem exactDist_of_ne (H : MultiHypergraph V E) {u v : V} (huv : u ≠ v) :
    exactDist H u v =
      ⨅ (S : unifiedIndex H) (S' : unifiedIndex H) (w : ExactWalk H S S')
        (_ : u ∈ S.1) (_ : v ∈ S'.1) (_ : 1 ≤ w.length) (_ : w.IsExactPath), (w.length : ℕ∞) := by
  classical
  rw [exactDist_def, Subsingleton.elim (Classical.dec _) inferInstance,
    ite_eq_right_iff.mpr fun h ↦ (huv h).elim]

theorem exactDist_le_of_exactPath {H : MultiHypergraph V E} {u v : V} (huv : u ≠ v)
    {S S' : unifiedIndex H} (w : ExactWalk H S S') (hu : u ∈ S.1) (hv : v ∈ S'.1)
    (hlen : 1 ≤ w.length) (hp : w.IsExactPath) : exactDist H u v ≤ (w.length : ℕ∞) := by
  rw [exactDist_of_ne H huv]
  exact iInf_le_of_le S (iInf_le_of_le S' (iInf_le_of_le w (iInf_le_of_le hu
    (iInf_le_of_le hv (iInf_le_of_le hlen (iInf_le _ hp))))))

theorem exactDist_le_of_exactWalk {H : MultiHypergraph V E} {u v : V} (huv : u ≠ v)
    {S S' : unifiedIndex H} (hSS' : S ≠ S') (w : ExactWalk H S S') (hu : u ∈ S.1) (hv : v ∈ S'.1) :
    exactDist H u v ≤ (w.length : ℕ∞) :=
  (exactDist_le_of_exactPath huv w.bypass hu hv
    (w.bypass_isExactPath.one_le_length_iff_ne.mpr hSS') w.bypass_isExactPath).trans
    (Nat.cast_le.mpr w.length_bypass_le)

/-- Exact distance is symmetric: `exactDist H u v = exactDist H v u`. -/
theorem exactDist_symm (H : MultiHypergraph V E) (u v : V) :
    exactDist H u v = exactDist H v u := by
  have hle : ∀ a b : V, exactDist H a b ≤ exactDist H b a := fun a b ↦ by
    by_cases hab : a = b; · subst hab; rfl
    rw [exactDist_of_ne H (Ne.symm hab)]
    refine le_iInf fun S ↦ le_iInf fun S' ↦ le_iInf fun w ↦ le_iInf fun hb ↦
      le_iInf fun ha ↦ le_iInf fun hlen ↦ le_iInf fun hp ↦ ?_
    rw [← w.length_reverse]
    exact exactDist_le_of_exactPath hab w.reverse ha hb (by rwa [w.length_reverse])
      (ExactWalk.isExactPath_reverse_iff.mpr hp)
  exact le_antisymm (hle u v) (hle v u)

theorem one_le_exactDist_of_ne (H : MultiHypergraph V E) {u v : V} (huv : u ≠ v) :
    1 ≤ exactDist H u v := by
  rw [exactDist_of_ne H huv]
  exact le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦
    le_iInf fun _ ↦ le_iInf fun hlen ↦ le_iInf fun _ ↦ Nat.one_le_cast.mpr hlen

/-- Semi-metric positivity: `exactDist H u v = 0 ↔ u = v`. -/
@[simp, grind =] theorem exactDist_eq_zero_iff (H : MultiHypergraph V E) (u v : V) :
    exactDist H u v = 0 ↔ u = v := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ exactDist_self H u⟩
  by_contra huv
  have h1 := one_le_exactDist_of_ne H huv
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- Attainment of finite positive exact distance by a shortest exact path. -/
theorem exists_exactPath_of_exactDist_eq_coe {H : MultiHypergraph V E} {u v : V} {t : ℕ}
    (ht : 1 ≤ t) (hd : exactDist H u v = (t : ℕ∞)) :
    u ≠ v ∧ ∃ (S S' : unifiedIndex H) (w : ExactWalk H S S'),
      u ∈ S.1 ∧ v ∈ S'.1 ∧ w.IsExactPath ∧ w.length = t := by
  have huv : u ≠ v := fun h ↦ by
    subst h
    rw [exactDist_self] at hd
    have h0 : t = 0 := Nat.cast_injective hd.symm
    omega
  refine ⟨huv, ?_⟩
  by_contra hnone; push Not at hnone
  have hge : ((t + 1 : ℕ) : ℕ∞) ≤ exactDist H u v := by
    rw [exactDist_of_ne H huv]
    refine le_iInf fun S ↦ le_iInf fun S' ↦ le_iInf fun w ↦ le_iInf fun hu ↦
      le_iInf fun hv ↦ le_iInf fun hlen ↦ le_iInf fun hp ↦ ?_
    have hle : (t : ℕ∞) ≤ (w.length : ℕ∞) := hd ▸ exactDist_le_of_exactPath huv w hu hv hlen hp
    exact Nat.cast_le.mpr
      (Nat.succ_le_of_lt ((Nat.cast_le.mp hle).lt_of_ne' (hnone S S' w hu hv hp)))
  rw [hd, Nat.cast_le] at hge; omega

theorem isExactlyConnected_iff_forall_exactDist_ne_top (H : MultiHypergraph V E) :
    IsExactlyConnected H ↔ ∀ ⦃u⦄, u ∈ H.verts → ∀ ⦃v⦄, v ∈ H.verts → exactDist H u v ≠ ⊤ := by
  refine ⟨fun hconn u hu v hv ↦ ?_, fun hfin u hu v hv huv ↦ ?_⟩
  · by_cases huv : u = v; · subst huv; simp
    obtain ⟨S, S', w, huS, hvS, hlen, hp⟩ := hconn hu hv huv
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top w.length)
      (exactDist_le_of_exactPath huv w huS hvS hlen hp)
  · obtain ⟨t, ht_eq⟩ := ENat.ne_top_iff_exists.mp (hfin hu hv)
    have ht1 : 1 ≤ t := Nat.one_le_cast.mp (ht_eq ▸ one_le_exactDist_of_ne H huv)
    obtain ⟨_, S, S', w, huS, hvS, hp, rfl⟩ := exists_exactPath_of_exactDist_eq_coe ht1 ht_eq.symm
    exact ⟨S, S', w, huS, hvS, ht1, hp⟩

private def nonMetricEdges : Fin 6 → Finset (Fin 7)
  | 0 => {0, 1} | 1 => {1, 2, 3} | 2 => {3, 4} | 3 => {2, 3, 5} | 4 => {5, 6} | 5 => {1, 2, 6}

private def nonMetricHypergraph : MultiHypergraph (Fin 7) (Fin 6) where
  verts := Finset.univ
  edges := Finset.univ
  inc := nonMetricEdges
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := (h (Finset.mem_univ _)).elim

private def nonMetricPotential (S : Finset (Fin 7)) : ℕ :=
  if S = {0} then 0 else if S = {1} then 1 else if S = {2, 3} ∨ S = {2, 6} then 2
  else if S = {5} then 3 else if S = {6} then 4 else if S = {1, 2} then 5
  else if S = {3} ∨ S = {2, 5} then 6 else 7

private lemma nonMetricPotential_step_decide :
    ∀ e : Fin 6, ∀ A ∈ (nonMetricEdges e).powerset,
      A.Nonempty → (nonMetricEdges e \ A).Nonempty →
        nonMetricPotential (nonMetricEdges e \ A) ≤ nonMetricPotential A + 1 := by
  intro e A hA hAne hdiff
  rw [Finset.mem_powerset] at hA
  have hcase2 : ∀ {a b : Fin 7}, a ≠ b → A ⊆ ({a, b} : Finset (Fin 7)) →
      A.Nonempty → (({a, b} : Finset (Fin 7)) \ A).Nonempty →
      A = {a} ∨ A = {b} := by
    intro a b _ hsub ⟨x, hx⟩ ⟨y, hy⟩
    have hy' := Finset.mem_sdiff.mp hy
    have hmem : ∀ z ∈ A, z = a ∨ z = b := fun z hz ↦ by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hsub hz
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
    · exfalso; apply hy'.2
      rcases Finset.mem_insert.mp hy'.1 with rfl | hy1
      · exact ha
      · rw [Finset.mem_singleton.mp hy1]; exact hb
    · left; ext z; simp only [Finset.mem_singleton]
      exact ⟨fun hz ↦ by rcases hmem z hz with rfl | rfl <;> tauto, fun hz ↦ hz ▸ ha⟩
    · right; ext z; simp only [Finset.mem_singleton]
      exact ⟨fun hz ↦ by rcases hmem z hz with rfl | rfl <;> tauto, fun hz ↦ hz ▸ hb⟩
    · exfalso; rcases hmem x hx with rfl | rfl <;> contradiction
  have hcase3 : ∀ {a b c : Fin 7}, A ⊆ ({a, b, c} : Finset (Fin 7)) →
      A.Nonempty → (({a, b, c} : Finset (Fin 7)) \ A).Nonempty →
      A = {a} ∨ A = {b} ∨ A = {c} ∨ A = {a, b} ∨ A = {a, c} ∨ A = {b, c} := by
    intro a b c hsub ⟨x, hx⟩ ⟨y, hy⟩
    have hy' := Finset.mem_sdiff.mp hy
    have hmem : ∀ z ∈ A, z = a ∨ z = b ∨ z = c := fun z hz ↦ by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hsub hz
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A
    · exfalso; apply hy'.2
      rcases Finset.mem_insert.mp hy'.1 with rfl | hy1
      · exact ha
      · rcases Finset.mem_insert.mp hy1 with rfl | hy2
        · exact hb
        · rw [Finset.mem_singleton.mp hy2]; exact hc
    · right; right; right; left; ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hz ↦ by rcases hmem z hz with rfl | rfl | rfl <;> tauto,
        by rintro (rfl | rfl) <;> assumption⟩
    · right; right; right; right; left; ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hz ↦ by rcases hmem z hz with rfl | rfl | rfl <;> tauto,
        by rintro (rfl | rfl) <;> assumption⟩
    · left; ext z; simp only [Finset.mem_singleton]
      exact ⟨fun hz ↦ by rcases hmem z hz with rfl | rfl | rfl <;> tauto,
        fun hz ↦ hz ▸ ha⟩
    · right; right; right; right; right; ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hz ↦ by rcases hmem z hz with rfl | rfl | rfl <;> tauto,
        by rintro (rfl | rfl) <;> assumption⟩
    · right; left; ext z; simp only [Finset.mem_singleton]
      exact ⟨fun hz ↦ by rcases hmem z hz with rfl | rfl | rfl <;> tauto,
        fun hz ↦ hz ▸ hb⟩
    · right; right; left; ext z; simp only [Finset.mem_singleton]
      exact ⟨fun hz ↦ by rcases hmem z hz with rfl | rfl | rfl <;> tauto,
        fun hz ↦ hz ▸ hc⟩
    · exfalso; rcases hmem x hx with rfl | rfl | rfl <;> contradiction
  fin_cases e
  · rcases hcase2 (by decide) hA hAne hdiff with rfl | rfl <;> decide
  · rcases hcase3 hA hAne hdiff with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases hcase2 (by decide) hA hAne hdiff with rfl | rfl <;> decide
  · rcases hcase3 hA hAne hdiff with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases hcase2 (by decide) hA hAne hdiff with rfl | rfl <;> decide
  · rcases hcase3 hA hAne hdiff with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma nonMetric_hend_aux :
    ∀ e : Fin 6, ∀ a : Fin 7, (a = 0 ∨ a = 4) →
      ∀ S₀ ∈ (nonMetricEdges e).powerset,
        a ∈ S₀ → S₀ ≠ nonMetricEdges e → S₀ = {a} := by
  intro e a ha S₀ hS₀ haS hne
  rw [Finset.mem_powerset] at hS₀
  have hmem : a ∈ nonMetricEdges e := hS₀ haS
  rcases ha with rfl | rfl
  · have he0 : e = 0 := by fin_cases e <;> simp_all [nonMetricEdges]
    subst he0
    have h1 : (1 : Fin 7) ∉ S₀ := fun h1 ↦ hne <| Finset.Subset.antisymm hS₀ fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact haS
      · rw [Finset.mem_singleton.mp hx1]; exact h1
    ext x; simp only [Finset.mem_singleton]
    exact ⟨fun hx ↦ by
      have := hS₀ hx
      simp only [nonMetricEdges, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · rfl
      · exact absurd hx h1,
      fun hx ↦ hx ▸ haS⟩
  · have he2 : e = 2 := by fin_cases e <;> simp_all [nonMetricEdges]
    subst he2
    have h3 : (3 : Fin 7) ∉ S₀ := fun h3 ↦ hne <| Finset.Subset.antisymm hS₀ fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact h3
      · rw [Finset.mem_singleton.mp hx1]; exact haS
    ext x; simp only [Finset.mem_singleton]
    exact ⟨fun hx ↦ by
      have := hS₀ hx
      simp only [nonMetricEdges, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact absurd hx h3
      · rfl,
      fun hx ↦ hx ▸ haS⟩

/-- Exact distance is *not* a metric in general: there exists a finite simple, exactly connected
hypergraph `H` on `Fin 7` and `u, w, v ∈ H.verts` with
`exactDist H u w + exactDist H w v < exactDist H u v` (`2 + 2 < 7`). -/
theorem exists_exactDist_not_triangle :
    ∃ (H : MultiHypergraph (Fin 7) (Fin 6)) (u w v : Fin 7),
      IsSimple H ∧ IsExactlyConnected H ∧ u ∈ H.verts ∧ w ∈ H.verts ∧ v ∈ H.verts ∧
        exactDist H u w + exactDist H w v < exactDist H u v := by
  let H := nonMetricHypergraph
  have hsimple : IsSimple H :=
    ⟨fun e _ ↦ by fin_cases e <;> decide,
     fun e₁ _ e₂ _ heq ↦ by
       fin_cases e₁ <;> fin_cases e₂ <;> first | rfl | (exfalso; revert heq; decide)⟩
  let P : Fin 8 → unifiedIndex H
    | 0 => singletonIndex H 0 (Finset.mem_univ _)
    | 1 => singletonIndex H 1 (Finset.mem_univ _)
    | 2 => ⟨{2, 3}, mem_unifiedIndex_iff.mpr <| Or.inr ⟨1, Finset.mem_univ _, by decide, by decide⟩⟩
    | 3 => singletonIndex H 5 (Finset.mem_univ _)
    | 4 => singletonIndex H 6 (Finset.mem_univ _)
    | 5 => ⟨{1, 2}, mem_unifiedIndex_iff.mpr <| Or.inr ⟨1, Finset.mem_univ _, by decide, by decide⟩⟩
    | 6 => singletonIndex H 3 (Finset.mem_univ _)
    | 7 => singletonIndex H 4 (Finset.mem_univ _)
  let Pset : Fin 8 → Finset (Fin 7)
    | 0 => {0} | 1 => {1} | 2 => {2, 3} | 3 => {5} | 4 => {6} | 5 => {1, 2} | 6 => {3} | 7 => {4}
  have hPval : ∀ k : Fin 8, (P k).1 = Pset k := fun k ↦ by fin_cases k <;> rfl
  have hstep : ∀ (k₁ k₂ : Fin 8) (e : Fin 6),
      Disjoint (Pset k₁) (Pset k₂) → Pset k₁ ∪ Pset k₂ = nonMetricEdges e →
      (assocGraph H).Adj (P k₁) (P k₂) := fun k₁ k₂ e hd hu ↦
    assocGraph_adj_of_step (e := e) (Finset.mem_univ _)
      (by rwa [hPval, hPval]) (by
        rw [Subsingleton.elim (Classical.decEq (Fin 7)) inferInstance, hPval, hPval]
        exact hu)
  have hadjP : ∀ i : Fin 7, (assocGraph H).Adj (P i.castSucc) (P i.succ) := by
    intro i; fin_cases i
    · exact hstep 0 1 0 (by decide) (by decide)
    · exact hstep 1 2 1 (by decide) (by decide)
    · exact hstep 2 3 3 (by decide) (by decide)
    · exact hstep 3 4 4 (by decide) (by decide)
    · exact hstep 4 5 5 (by decide) (by decide)
    · exact hstep 5 6 1 (by decide) (by decide)
    · exact hstep 6 7 2 (by decide) (by decide)
  have hreachP0 : ∀ k : Fin 8, (assocGraph H).Reachable (P 0) (P k) := fun ⟨k, hk⟩ ↦ by
    induction k with
    | zero => exact .rfl
    | succ m ihm => exact (ihm (by omega)).trans (hadjP ⟨m, by omega⟩).reachable
  have hconn : IsExactlyConnected H := by
    intro u _ v _ huv
    let idx : Fin 7 → Fin 8 | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 6 | 4 => 7 | 5 => 3 | 6 => 4
    have hmem : ∀ x : Fin 7, x ∈ (P (idx x)).1 := fun x ↦ by
      rw [hPval]; fin_cases x <;> decide
    have hne : P (idx u) ≠ P (idx v) := fun h ↦ by
      have hv : Pset (idx u) = Pset (idx v) := by
        simpa only [hPval] using congrArg (fun z : unifiedIndex H ↦ z.1) h
      revert huv hv; fin_cases u <;> fin_cases v <;> decide
    have hr : (assocGraph H).Reachable (P (idx u)) (P (idx v)) :=
      (hreachP0 (idx u)).symm.trans (hreachP0 (idx v))
    let w := (assocWalkToExactWalk hr.some).bypass
    exact ⟨P (idx u), P (idx v), w, hmem u, hmem v,
      (ExactWalk.bypass_isExactPath _).one_le_length_iff_ne.mpr hne, ExactWalk.bypass_isExactPath _⟩
  have hd02 : exactDist H 0 2 ≤ 2 :=
    exactDist_le_of_exactWalk (by decide)
      (fun h ↦ absurd (by simpa only [hPval] using congrArg (fun z : unifiedIndex H ↦ z.1) h)
        (by decide))
      (assocWalkToExactWalk (.cons (hadjP 0) (.cons (hadjP 1) .nil)))
      (by rw [hPval]; decide) (by rw [hPval]; decide)
  have hd24 : exactDist H 2 4 ≤ 2 :=
    exactDist_le_of_exactWalk (by decide)
      (fun h ↦ absurd (by simpa only [hPval] using congrArg (fun z : unifiedIndex H ↦ z.1) h)
        (by decide))
      (assocWalkToExactWalk (.cons (hadjP 5) (.cons (hadjP 6) .nil)))
      (by rw [hPval]; decide) (by rw [hPval]; decide)
  have hpot_walk : ∀ {A B : unifiedIndex H} (w : ExactWalk H A B),
      nonMetricPotential B.1 ≤ nonMetricPotential A.1 + w.length := by
    intro A B w; induction w with
    | nil => simp
    | @cons X₀ X₁ X₂ e _ hd hu rest ih =>
      have hu' : X₀.1 ∪ X₁.1 = nonMetricEdges e := by
        rwa [Subsingleton.elim (Classical.decEq (Fin 7)) inferInstance] at hu
      have hX₁ : X₁.1 = nonMetricEdges e \ X₀.1 := by
        rw [← hu', Finset.union_sdiff_cancel_left hd]
      have hstep := nonMetricPotential_step_decide e X₀.1
        (Finset.mem_powerset.mpr (hu' ▸ Finset.subset_union_left))
        (nonempty_of_mem_unifiedIndex X₀.2) (hX₁ ▸ nonempty_of_mem_unifiedIndex X₁.2)
      rw [← hX₁] at hstep
      have hlen : (ExactWalk.cons e ‹_› hd hu rest).length = rest.length + 1 := rfl
      omega
  have hend_singleton : ∀ (a : Fin 7), (a = 0 ∨ a = 4) →
      ∀ S : unifiedIndex H, a ∈ S.1 → S.1 = {a} := by
    intro a ha S hmem
    rcases mem_unifiedIndex_iff.mp S.2 with ⟨v, _, hv⟩ | ⟨e, _, _, hss⟩
    · rw [hv] at hmem ⊢; simp [Finset.mem_singleton.mp hmem]
    · exact nonMetric_hend_aux e a ha S.1 (Finset.mem_powerset.mpr hss.subset) hmem hss.ne
  have hd04 : 7 ≤ exactDist H 0 4 := by
    rw [exactDist_of_ne H (by decide)]
    refine le_iInf fun S ↦ le_iInf fun S' ↦ le_iInf fun w ↦ le_iInf fun h0 ↦
      le_iInf fun h4 ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ Nat.cast_le.mpr ?_
    have hp := hpot_walk w
    rw [hend_singleton 0 (Or.inl rfl) S h0, hend_singleton 4 (Or.inr rfl) S' h4] at hp
    simpa [show nonMetricPotential {0} = 0 by decide,
      show nonMetricPotential {4} = 7 by decide] using hp
  refine ⟨H, 0, 2, 4, hsimple, hconn, Finset.mem_univ _, Finset.mem_univ _, Finset.mem_univ _, ?_⟩
  calc exactDist H 0 2 + exactDist H 2 4 ≤ 2 + 2 := add_le_add hd02 hd24
    _ < 7 := by decide
    _ ≤ exactDist H 0 4 := hd04

/-- The *exact diameter* $ED(H)$ of a multi-hypergraph `H`. -/
noncomputable def exactDiam (H : MultiHypergraph V E) : ℕ :=
  H.verts.sup fun u ↦ H.verts.sup fun v ↦ (exactDist H u v).toNat

lemma exactDiam_def (H : MultiHypergraph V E) :
    exactDiam H = H.verts.sup fun u ↦ H.verts.sup fun v ↦ (exactDist H u v).toNat := rfl

theorem toNat_exactDist_le_exactDiam {H : MultiHypergraph V E} {u v : V}
    (hu : u ∈ H.verts) (hv : v ∈ H.verts) : (exactDist H u v).toNat ≤ exactDiam H :=
  (Finset.le_sup (f := fun w ↦ (exactDist H u w).toNat) hv).trans
    (Finset.le_sup (f := fun z ↦ H.verts.sup fun w ↦ (exactDist H z w).toNat) hu)

theorem exactDist_le_exactDiam {H : MultiHypergraph V E} (hconn : IsExactlyConnected H)
    {u v : V} (hu : u ∈ H.verts) (hv : v ∈ H.verts) : exactDist H u v ≤ (exactDiam H : ℕ∞) := by
  rw [← ENat.natCast_toNat ((isExactlyConnected_iff_forall_exactDist_ne_top H).mp hconn hu hv),
    Nat.cast_le]
  exact toNat_exactDist_le_exactDiam hu hv

/-- Attainment of `exactDiam H` on a nonempty, exactly connected hypergraph. -/
theorem exists_exactDist_eq_exactDiam {H : MultiHypergraph V E} (hV : H.verts.Nonempty)
    (hconn : IsExactlyConnected H) :
    ∃ u ∈ H.verts, ∃ v ∈ H.verts, exactDist H u v = (exactDiam H : ℕ∞) := by
  obtain ⟨u, hu, hu_eq⟩ := Finset.exists_mem_eq_sup H.verts hV
    (fun z ↦ H.verts.sup fun w ↦ (exactDist H z w).toNat)
  obtain ⟨v, hv, hv_eq⟩ := Finset.exists_mem_eq_sup H.verts hV
    (fun w ↦ (exactDist H u w).toNat)
  refine ⟨u, hu, v, hv, ?_⟩
  rw [exactDiam_def, hu_eq, hv_eq,
    ENat.natCast_toNat ((isExactlyConnected_iff_forall_exactDist_ne_top H).mp hconn hu hv)]

/-- Connectedness of `assocGraph H` implies `IsExactlyConnected H` and `exactDiam H ≤ G_H.diam`. -/
theorem isExactlyConnected_of_connected_assocGraph {H : MultiHypergraph V E}
    (hconn : (assocGraph H).Connected) : IsExactlyConnected H := by
  intro u hu v hv huv
  let Su := singletonIndex H u hu; let Sv := singletonIndex H v hv
  have hSuv : Su ≠ Sv := fun h ↦ huv <| by
    simpa [Su, Sv, coe_singletonIndex] using congrArg (fun z : unifiedIndex H ↦ z.1) h
  obtain ⟨p, hp_path, _⟩ := hconn.exists_path_of_dist Su Sv
  let w := assocWalkToExactWalk p
  have hw_path : w.IsExactPath := by
    rwa [← isPath_exactWalkToAssocWalk_iff, exactWalkToAssocWalk_assocWalkToExactWalk]
  exact ⟨Su, Sv, w, by simp [Su, coe_singletonIndex], by simp [Sv, coe_singletonIndex],
    hw_path.one_le_length_iff_ne.mpr hSuv, hw_path⟩

theorem exactDiam_le_diam_assocGraph {H : MultiHypergraph V E}
    (hconn : (assocGraph H).Connected) : exactDiam H ≤ (assocGraph H).diam := by
  rw [exactDiam_def]
  refine Finset.sup_le fun u hu ↦ Finset.sup_le fun v hv ↦ ?_
  by_cases huv : u = v; · subst huv; simp
  let Su := singletonIndex H u hu; let Sv := singletonIndex H v hv
  have hSuv : Su ≠ Sv := fun h ↦ huv <| by
    simpa [Su, Sv, coe_singletonIndex] using congrArg (fun z : unifiedIndex H ↦ z.1) h
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist Su Sv
  let w := assocWalkToExactWalk p
  have hw_path : w.IsExactPath := by
    rwa [← isPath_exactWalkToAssocWalk_iff, exactWalkToAssocWalk_assocWalkToExactWalk]
  have hd_le : exactDist H u v ≤ ((assocGraph H).dist Su Sv : ℕ∞) := by
    rw [← hp_len, ← exactWalkToAssocWalk_assocWalkToExactWalk p]
    change exactDist H u v ≤ ((exactWalkToAssocWalk w).length : ℕ∞)
    rw [length_exactWalkToAssocWalk]
    exact exactDist_le_of_exactPath huv w (by simp [Su, coe_singletonIndex])
      (by simp [Sv, coe_singletonIndex]) (hw_path.one_le_length_iff_ne.mpr hSuv) hw_path
  have hediam_fin : (assocGraph H).ediam ≠ ⊤ :=
    have : Nonempty (unifiedIndex H) := ⟨Su⟩
    SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  exact (ENat.toNat_le_toNat hd_le (ENat.natCast_ne_top _)).trans
    (by simpa using SimpleGraph.dist_le_diam hediam_fin (u := Su) (v := Sv))

end ExactMetricAndDiameter

/-! ### Subsection 5.4: Walk counting (Lemma 5.2), linear independence (Lemma 5.3), Theorem 5.1 -/

section WalkCountingAndLinearIndependence

variable {V E : Type*}

/-- Every exact walk of length `l` is uniquely determined by its `parts` and `edgeList` in finite
bounded lists, so `{w : ExactWalk H Sᵢ Sⱼ // w.length = l}` is finite. -/
instance instFiniteExactWalkLength (H : MultiHypergraph V E) (Sᵢ Sⱼ : unifiedIndex H) (l : ℕ) :
    Finite {w : ExactWalk H Sᵢ Sⱼ // w.length = l} := by
  induction l generalizing Sᵢ with
  | zero =>
    have : Subsingleton {w : ExactWalk H Sᵢ Sⱼ // w.length = 0} :=
      ⟨fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ by
        cases w₁ with
        | nil => cases w₂ with | nil => rfl | cons _ _ _ _ _ => simp at hw₂
        | cons _ _ _ _ _ => simp at hw₁⟩
    exact Finite.of_subsingleton
  | succ m ih =>
    let stepType := Σ S₁ : unifiedIndex H,
      {e : H.edges // Disjoint Sᵢ.1 S₁.1 ∧
        (let _ := Classical.decEq V; Sᵢ.1 ∪ S₁.1) = H.inc e.1} ×
      {rest : ExactWalk H S₁ Sⱼ // rest.length = m}
    have : Finite stepType := by
      have := fun S₁ ↦ ih S₁; infer_instance
    refine Finite.of_injective (β := stepType)
      (fun ⟨w, hw⟩ ↦ by
        cases w with
        | nil => exact absurd hw (by simp)
        | @cons _ S₁ _ e he hd hu rest =>
          exact ⟨S₁, ⟨⟨e, he⟩, hd, hu⟩, ⟨rest, Nat.succ.inj hw⟩⟩) ?_
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
    cases w₁ with
    | nil => simp at hw₁
    | cons e₁ he₁ hd₁ hu₁ r₁ =>
      cases w₂ with
      | nil => simp at hw₂
      | cons e₂ he₂ hd₂ hu₂ r₂ =>
        dsimp only at heq
        rcases Sigma.mk.inj heq with ⟨rfl, hpair⟩
        rcases Prod.mk.inj (eq_of_heq hpair) with ⟨he_sub, hr_sub⟩
        have he_eq : e₁ = e₂ := congrArg (fun z : H.edges ↦ z.1)
          (congrArg (fun p : {e : H.edges // _} ↦ p.1) he_sub)
        have hr_eq : r₁ = r₂ := congrArg Subtype.val hr_sub
        subst he_eq hr_eq; rfl

/-- **Exact-Walk Matrix Power Formula** over `ℕ`: for any loopless multi-hypergraph `H`, the
`(Sᵢ, Sⱼ)`-entry of `unifiedMatrix ℕ H ^ l` counts exact walks of length `l` from `Sᵢ` to `Sⱼ`. -/
theorem unifiedMatrix_pow_apply_eq_card_exactWalk_nat {H : MultiHypergraph V E}
    (hH : IsLoopless H) (l : ℕ) (Sᵢ Sⱼ : unifiedIndex H) :
    let _ := Classical.decEq (unifiedIndex H)
    (unifiedMatrix ℕ H ^ l) Sᵢ Sⱼ = Nat.card {w : ExactWalk H Sᵢ Sⱼ // w.length = l} := by
  classical
  intro _
  induction l generalizing Sᵢ with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs with h
    · subst h
      have : Unique {w : ExactWalk H Sᵢ Sᵢ // w.length = 0} :=
        { default := ⟨.nil, rfl⟩
          uniq := fun ⟨w, hw⟩ ↦ by cases w with | nil => rfl | cons _ _ _ _ _ => simp at hw }
      exact Nat.card_unique.symm
    · have : IsEmpty {w : ExactWalk H Sᵢ Sⱼ // w.length = 0} :=
        ⟨fun ⟨w, hw⟩ ↦ by cases w with | nil => exact h rfl | cons _ _ _ _ _ => simp at hw⟩
      exact Nat.card_of_isEmpty.symm
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    let stepEquiv : {w : ExactWalk H Sᵢ Sⱼ // w.length = m + 1} ≃
        Σ S₁ : unifiedIndex H,
          {e : H.edges // Disjoint Sᵢ.1 S₁.1 ∧
            (let _ := Classical.decEq V; Sᵢ.1 ∪ S₁.1) = H.inc e.1} ×
          {rest : ExactWalk H S₁ Sⱼ // rest.length = m} :=
      { toFun := fun ⟨w, hw⟩ ↦ match w, hw with
          | @ExactWalk.cons _ _ _ _ S₁ _ e he hd hu rest, hw =>
            ⟨S₁, ⟨⟨e, he⟩, hd, hu⟩, ⟨rest, Nat.succ.inj hw⟩⟩
        invFun := fun ⟨_, ⟨⟨e, he⟩, hd, hu⟩, ⟨rest, hr⟩⟩ ↦
          ⟨ExactWalk.cons e he hd hu rest, congrArg Nat.succ hr⟩
        left_inv := fun ⟨w, hw⟩ ↦ by cases w with | nil => simp at hw | cons _ _ _ _ _ => rfl
        right_inv := fun ⟨_, ⟨⟨_, _⟩, _, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    rw [Nat.card_congr stepEquiv, Nat.card_sigma]
    refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
    rw [Nat.card_prod, ← ih S₁]
    congr 1
    by_cases hdisj : Disjoint Sᵢ.1 S₁.1
    · rw [unifiedMatrix_apply_of_disjoint ℕ H hdisj]
      dsimp only
      rw [Subsingleton.elim (Classical.decEq V) inferInstance, edgeMult_def]
      simp only [Nat.cast_id]
      let fEquiv : {e : E // e ∈ H.edges.filter (fun e ↦ H.inc e = Sᵢ.1 ∪ S₁.1)} ≃
          {e : H.edges // Disjoint Sᵢ.1 S₁.1 ∧
            (let _ := Classical.decEq V; Sᵢ.1 ∪ S₁.1) = H.inc e.1} :=
        { toFun := fun ⟨e, he⟩ ↦
            ⟨⟨e, (Finset.mem_filter.mp he).1⟩, hdisj, by
              rw [Subsingleton.elim (Classical.decEq V) inferInstance]
              exact (Finset.mem_filter.mp he).2.symm⟩
          invFun := fun ⟨⟨e, he⟩, _, hu⟩ ↦
            ⟨e, Finset.mem_filter.mpr ⟨he, by
              rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hu
              exact hu.symm⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl }
      rw [← Nat.card_congr fEquiv, Fintype.card_eq_nat_card.symm, Fintype.card_coe]
      congr 1; ext e
      rw [Subsingleton.elim (Classical.decPred _) inferInstance]
    · have hzero : unifiedMatrix ℕ H Sᵢ S₁ = 0 := by
        by_cases heq : Sᵢ = S₁
        · subst heq; exact unifiedMatrix_apply_diag_of_isLoopless ℕ hH Sᵢ
        · exact unifiedMatrix_apply_of_ne_of_not_disjoint ℕ H heq hdisj
      have hempty : IsEmpty {e : H.edges // Disjoint Sᵢ.1 S₁.1 ∧
          (let _ := Classical.decEq V; Sᵢ.1 ∪ S₁.1) = H.inc e.1} :=
        ⟨fun ⟨_, hd, _⟩ ↦ hdisj hd⟩
      rw [hzero, Nat.card_of_isEmpty]

/-- **Exact-Walk Matrix Power Formula (Lemma 5.2)** over any semiring `R`: for any loopless
multi-hypergraph `H`, `(unifiedMatrix R H ^ l) Sᵢ Sⱼ` equals the cast of the number of length-`l`
exact walks from `Sᵢ` to `Sⱼ`. -/
theorem unifiedMatrix_pow_apply_eq_card_exactWalk (R : Type*) [Semiring R] {H : MultiHypergraph V E}
    (hH : IsLoopless H) (l : ℕ) (Sᵢ Sⱼ : unifiedIndex H) :
    let _ := Classical.decEq (unifiedIndex H)
    (unifiedMatrix R H ^ l) Sᵢ Sⱼ = (Nat.card {w : ExactWalk H Sᵢ Sⱼ // w.length = l} : R) := by
  classical
  intro _
  rw [← map_unifiedMatrix (Nat.castRingHom R) H, ← RingHom.mapMatrix_apply, ← map_pow,
    RingHom.mapMatrix_apply, Matrix.map_apply, Nat.coe_castRingHom,
    unifiedMatrix_pow_apply_eq_card_exactWalk_nat hH]

private lemma exists_exactWalk_length_le_of_pow_pos {H : MultiHypergraph V E} :
    ∀ {j : ℕ} {A B : unifiedIndex H},
      let _ := Classical.decEq (unifiedIndex H)
      1 ≤ (unifiedMatrix ℕ H ^ j) A B → ∃ w : ExactWalk H A B, w.length ≤ j
  | 0, A, B => by
    classical
    intro _ hpos
    rw [pow_zero, Matrix.one_apply] at hpos
    split_ifs at hpos with h
    · subst h; exact ⟨.nil, le_rfl⟩
    · simp at hpos
  | j + 1, A, B => by
    classical
    intro _ hpos
    rw [pow_succ, Matrix.mul_apply] at hpos
    obtain ⟨X, _, hX⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    have h1 : 1 ≤ (unifiedMatrix ℕ H ^ j) A X := by
      by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hX
    have h2 : 1 ≤ unifiedMatrix ℕ H X B := by
      by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hX
    obtain ⟨w₀, hw₀⟩ := exists_exactWalk_length_le_of_pow_pos h1
    by_cases hXB : X = B
    · subst hXB; exact ⟨w₀, hw₀.trans (Nat.le_succ j)⟩
    · have hdisj : Disjoint X.1 B.1 := by
        by_contra hnd; rw [unifiedMatrix_apply_of_ne_of_not_disjoint ℕ H hXB hnd] at h2; simp at h2
      rw [unifiedMatrix_apply_of_disjoint ℕ H hdisj,
        Subsingleton.elim (Classical.decEq V) inferInstance] at h2
      obtain ⟨e, he, hinc⟩ := mem_distinctEdges_iff.mp
        (mem_distinctEdges_iff_edgeMult_pos.mpr (Nat.zero_lt_of_lt h2))
      exact ⟨w₀.append (ExactWalk.consOfUnion e he hdisj hinc.symm .nil), by
        rw [ExactWalk.length_append, ExactWalk.length_consOfUnion, ExactWalk.length_nil]; omega⟩

private lemma exactWalk_split_at {H : MultiHypergraph V E} :
    ∀ {A B : unifiedIndex H} (w : ExactWalk H A B) (m : ℕ), m ≤ w.length →
      ∃ (X : unifiedIndex H) (w₁ : ExactWalk H A X) (w₂ : ExactWalk H X B),
        w₁.length = m ∧ w₂.length = w.length - m ∧ w = w₁.append w₂
  | A, _, w, 0, _ => ⟨A, .nil, w, rfl, (Nat.sub_zero _).symm, rfl⟩
  | _, _, .nil, m + 1, hm => absurd hm (by simp)
  | _, _, .cons e he hd hu rest, m + 1, hm => by
    have hm_le : m ≤ rest.length := by
      have hlen : (ExactWalk.cons e he hd hu rest).length = rest.length + 1 := rfl
      omega
    obtain ⟨X, w₁, w₂, hl₁, hl₂, rfl⟩ := exactWalk_split_at rest m hm_le
    have hlen : (ExactWalk.cons e he hd hu (w₁.append w₂)).length =
        (w₁.append w₂).length + 1 := rfl
    exact ⟨X, .cons e he hd hu w₁, w₂, congrArg Nat.succ hl₁, by omega, rfl⟩

private lemma pow_pos_of_exactWalk {H : MultiHypergraph V E} :
    ∀ {A B : unifiedIndex H} (w : ExactWalk H A B),
      let _ := Classical.decEq (unifiedIndex H)
      1 ≤ (unifiedMatrix ℕ H ^ w.length) A B
  | A, _, .nil => by
    classical
    intro _
    rw [ExactWalk.length_nil, pow_zero, Matrix.one_apply_eq]
  | A, B, @ExactWalk.cons _ _ _ _ X _ e he hd hu rest => by
    classical
    intro _
    rw [ExactWalk.length_cons, pow_succ', Matrix.mul_apply]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ X))
    have hstep : 1 ≤ unifiedMatrix ℕ H A X := by
      rw [unifiedMatrix_apply_of_disjoint ℕ H hd,
        Subsingleton.elim (Classical.decEq V) inferInstance]
      rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hu
      exact Nat.succ_le_of_lt (mem_distinctEdges_iff_edgeMult_pos.mp
        (mem_distinctEdges_iff.mpr ⟨e, he, hu.symm⟩))
    exact Nat.mul_le_mul hstep (pow_pos_of_exactWalk rest)

/-- **Linear Independence of Unified Matrix Powers (Lemma 5.3)**: over any characteristic-zero
field `K` (including `ℝ` and `ℂ`), if `u, v ∈ H.verts` satisfy `exactDist H u v = (t : ℕ∞)`, then
`I, U(H), U(H)^2, ..., U(H)^t` are linearly independent over `K`. -/
theorem linearIndependent_pow_unifiedMatrix_of_exactDist (K : Type*) [Field K] [CharZero K]
    {H : MultiHypergraph V E} {u v : V} (hu : u ∈ H.verts) (_hv : v ∈ H.verts) {t : ℕ}
    (hdist : exactDist H u v = (t : ℕ∞)) :
    let _ := Classical.decEq (unifiedIndex H)
    LinearIndependent K (fun m : Fin (t + 1) ↦ (unifiedMatrix K H) ^ (m : ℕ)) := by
  classical
  intro _
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcast : ∀ (j : ℕ) (A B : unifiedIndex H),
      (unifiedMatrix K H ^ j) A B = ((unifiedMatrix ℕ H ^ j) A B : K) := fun j A B ↦ by
    rw [← map_unifiedMatrix (Nat.castRingHom K) H, ← RingHom.mapMatrix_apply, ← map_pow,
      RingHom.mapMatrix_apply, Matrix.map_apply, Nat.coe_castRingHom]
  rcases eq_or_ne t 0 with rfl | ht0
  · intro i; fin_cases i
    let S₀ := singletonIndex H u hu
    have heval := congrArg (fun M : Matrix (unifiedIndex H) (unifiedIndex H) K ↦ M S₀ S₀) hc
    simpa [S₀] using heval
  · obtain ⟨huv, S₀, Sₜ, w, huS₀, hvSₜ, hpath, hw_len⟩ :=
      exists_exactPath_of_exactDist_eq_coe (Nat.pos_of_ne_zero ht0) hdist
    have hS₀_ne_Sₜ : S₀ ≠ Sₜ := hpath.one_le_length_iff_ne.mp (by omega)
    have hsplit : ∀ m : Fin (t + 1),
        1 ≤ (unifiedMatrix ℕ H ^ (m : ℕ)) S₀
          (Classical.choose (exactWalk_split_at w m (by omega))) ∧
        ∀ j < (m : ℕ), (unifiedMatrix ℕ H ^ j) S₀
          (Classical.choose (exactWalk_split_at w m (by omega))) = 0 := by
      intro m
      set Xm := Classical.choose (exactWalk_split_at w m (by omega))
      obtain ⟨w₁, w₂, hl₁, hl₂, _⟩ := Classical.choose_spec (exactWalk_split_at w m (by omega))
      refine ⟨hl₁ ▸ pow_pos_of_exactWalk w₁, fun j hj ↦ ?_⟩
      by_contra hne0
      obtain ⟨w_short, hws⟩ := exists_exactWalk_length_le_of_pow_pos (Nat.pos_of_ne_zero hne0)
      have hd_le := exactDist_le_of_exactWalk huv hS₀_ne_Sₜ (w_short.append w₂) huS₀ hvSₜ
      rw [hdist, ExactWalk.length_append, Nat.cast_le] at hd_le
      omega
    suffices ∀ d ≤ t, ∀ m : Fin (t + 1), t - (m : ℕ) = d → c m = 0 from
      fun m ↦ this (t - m) (Nat.sub_le _ _) m rfl
    intro d; induction d using Nat.strongRecOn with
    | ind d ihd =>
      intro hd_le m hdm
      set Xm := Classical.choose (exactWalk_split_at w m (by omega))
      have heval : ∑ i : Fin (t + 1), c i * (unifiedMatrix K H ^ (i : ℕ)) S₀ Xm = 0 := by
        simpa [Matrix.sum_apply, Matrix.smul_apply] using
          congrArg (fun M : Matrix (unifiedIndex H) (unifiedIndex H) K ↦ M S₀ Xm) hc
      rw [Finset.sum_eq_single m] at heval
      · rw [hcast] at heval
        have hpos : 1 ≤ (unifiedMatrix ℕ H ^ (m : ℕ)) S₀ Xm := (hsplit m).1
        exact (mul_eq_zero.mp heval).resolve_right (Nat.cast_ne_zero.mpr (by omega))
      · intro i _ him
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne him) with hlt | hgt
        · rw [hcast, (hsplit m).2 i hlt, Nat.cast_zero, mul_zero]
        · rw [ihd (t - i) (by omega) (Nat.sub_le _ _) i rfl, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ m)).elim

/-- Specialization of linear independence of unified matrix powers over `ℝ`. -/
theorem linearIndependent_pow_unifiedMatrix_real {H : MultiHypergraph V E} {u v : V}
    (hu : u ∈ H.verts) (hv : v ∈ H.verts) {t : ℕ} (hdist : exactDist H u v = (t : ℕ∞)) :
    let _ := Classical.decEq (unifiedIndex H)
    LinearIndependent ℝ (fun m : Fin (t + 1) ↦ (unifiedMatrix ℝ H) ^ (m : ℕ)) :=
  linearIndependent_pow_unifiedMatrix_of_exactDist ℝ hu hv hdist

/-- Specialization of linear independence of unified matrix powers over `ℂ`. -/
theorem linearIndependent_pow_unifiedMatrix_complex {H : MultiHypergraph V E} {u v : V}
    (hu : u ∈ H.verts) (hv : v ∈ H.verts) {t : ℕ} (hdist : exactDist H u v = (t : ℕ∞)) :
    let _ := Classical.decEq (unifiedIndex H)
    LinearIndependent ℂ (fun m : Fin (t + 1) ↦ (unifiedMatrix ℂ H) ^ (m : ℕ)) :=
  linearIndependent_pow_unifiedMatrix_of_exactDist ℂ hu hv hdist

/-- Simple-hypergraph specialization over `ℂ`. -/
theorem IsSimple.linearIndependent_pow_unifiedMatrix {H : MultiHypergraph V E}
    (_hH : IsSimple H) {u v : V} (hu : u ∈ H.verts) (hv : v ∈ H.verts) {t : ℕ}
    (hdist : exactDist H u v = (t : ℕ∞)) :
    let _ := Classical.decEq (unifiedIndex H)
    LinearIndependent ℂ (fun m : Fin (t + 1) ↦ (unifiedMatrix ℂ H) ^ (m : ℕ)) :=
  linearIndependent_pow_unifiedMatrix_complex hu hv hdist

private lemma mulVec_aeval_of_mulVec_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (μ : ℝ) (hb : A *ᵥ b = μ • b) (Q : ℝ[X]) :
    (Polynomial.aeval A Q) *ᵥ b = Q.eval μ • b := by
  induction Q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, Matrix.add_mulVec, ihp, ihq, Polynomial.eval_add, add_smul]
  | monomial n a =>
    have hpow : ∀ k : ℕ, (A ^ k) *ᵥ b = (μ ^ k) • b := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hb, smul_smul,
          pow_succ', mul_comm (μ ^ k) μ]
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Matrix.smul_mulVec, hpow, smul_smul]

/-- **Distinct-Eigenvalue Bound on Exact Diameter (Theorem 5.1)**: if `H` is a nonempty, exactly
connected multi-hypergraph with `ℓ` distinct unified eigenvalues, then `exactDiam H ≤ ℓ - 1`. -/
theorem exactDiam_le_card_distinct_unifiedEigenvalues_sub_one {H : MultiHypergraph V E}
    (hV : H.verts.Nonempty) (hconn : IsExactlyConnected H) :
    let _ := Classical.decEq ℝ
    exactDiam H ≤ #(unifiedSpectrum H).toFinset - 1 := by
  classical
  rw [Subsingleton.elim (Classical.decEq ℝ) inferInstance]
  obtain ⟨u, hu, v, hv, hdist⟩ := exists_exactDist_eq_exactDiam hV hconn
  have hlin := linearIndependent_pow_unifiedMatrix_real hu hv hdist
  set S_eig : Finset ℝ := (unifiedSpectrum H).toFinset
  set ℓ : ℕ := #S_eig
  let P : ℝ[X] := ∏ μ ∈ S_eig, (Polynomial.X - Polynomial.C μ)
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = ℓ := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp [ℓ]
  set A := unifiedMatrix ℝ H
  let hA := isHermitian_unifiedMatrix_real H
  have haeval_zero : Polynomial.aeval A P = 0 := by
    apply Matrix.toEuclideanLin.injective
    rw [map_zero]
    apply hA.eigenvectorBasis.toBasis.ext
    intro j
    rw [LinearMap.zero_apply, OrthonormalBasis.coe_toBasis]
    have hmem : hA.eigenvalues j ∈ S_eig := by
      rw [Multiset.mem_toFinset, ← roots_unifiedCharpoly_eq_unifiedSpectrum, unifiedCharpoly_def,
        Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
        hA.roots_charpoly_eq_eigenvalues]
      exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have heval0 : P.eval (hA.eigenvalues j) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hmem (by simp)
    apply PiLp.ext; intro x
    have hm := congrFun (mulVec_aeval_of_mulVec_eq_smul A ⇑(hA.eigenvectorBasis j)
      (hA.eigenvalues j) (hA.mulVec_eigenvectorBasis j) P) x
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, heval0] using hm
  by_contra hgt
  have hS_pos : 0 < ℓ := by
    have hcard_pos : 0 < Multiset.card (unifiedSpectrum H) := by simpa using eIndex_pos hV
    obtain ⟨μ, hμ⟩ := Multiset.card_pos_iff_exists_mem.mp hcard_pos
    exact Finset.card_pos.mpr ⟨μ, Multiset.mem_toFinset.mpr hμ⟩
  have hlt : ℓ < exactDiam H + 1 := by
    have : ¬ exactDiam H ≤ ℓ - 1 := hgt
    omega
  have hsum : ∑ m : Fin (exactDiam H + 1), P.coeff (m : ℕ) • A ^ (m : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ P.coeff k • A ^ k) (exactDiam H + 1)]
    have hsup : P.natDegree + 1 ≤ exactDiam H + 1 := by omega
    rw [← Finset.sum_subset (Finset.range_mono hsup)]
    · rwa [← Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self P.natDegree)]
    · intro k _ hk_not
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hk_not; omega), zero_smul]
  have hcℓ : P.coeff ℓ = 0 := by
    rw [Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance] at hlin
    have h := Fintype.linearIndependent_iff.mp hlin (fun m ↦ P.coeff (m : ℕ)) hsum ⟨ℓ, hlt⟩
    simpa using h
  have hc1 : P.coeff ℓ = 1 := by rw [← hP_deg]; exact hP_monic.leadingCoeff
  linarith

end WalkCountingAndLinearIndependence

end Papers.arxiv_2411_07214
