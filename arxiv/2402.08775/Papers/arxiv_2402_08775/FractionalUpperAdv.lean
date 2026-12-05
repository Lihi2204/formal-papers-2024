module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thorben Tröbst, Rajan Udwani, "Almost Tight
   Bounds for Online Hypergraph Matching", arXiv:2402.08775, https://arxiv.org/abs/2402.08775.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08775.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Embedding.Basic

/-!
# Fractional Online Hypergraph Matching: Adaptive Adversary Construction

This module implements the pullback along embeddings `ℕ ↪ V` and the repaired adaptive adversary
with average-load telescoping used to prove Theorem `thm:frac_ub` (`main.tex:441-446`) in
`Papers.arxiv_2402_08775.FractionalUpper`.

## Main definitions

* `Papers.arxiv_2402_08775.pullbackFracAlg`: pullback of a deterministic fractional online
  algorithm on `V` along an embedding `ℕ ↪ V`.

## Main results

* `Papers.arxiv_2402_08775.isDetFracCompetitive_pullback`: pulling back along `ℕ ↪ V` preserves
  `k`-uniform deterministic fractional competitiveness.
* `Papers.arxiv_2402_08775.advRun_ratio_bound`: non-asymptotic upper bound on the competitive
  ratio of any deterministic fractional online algorithm on `ℕ`.
-/

public section

namespace Papers.arxiv_2402_08775

/-! ### Pulling back deterministic fractional algorithms along embeddings -/

section Pullback

variable {V : Type*} [DecidableEq V]

private theorem list_sum_eq_fin_sum (l : List ℝ) :
    l.sum = ∑ j : Fin l.length, l[j.1] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, ih]
    exact (Fin.sum_univ_succ (n := t.length) (f := fun j : Fin (t.length + 1) ↦ (a :: t)[j.1])).symm

private theorem totalWeight_eq_sum_vec (A : DetFracAlg ℕ) (arrivals : List (Finset ℕ)) :
    A.totalWeight arrivals = ∑ j : Fin arrivals.length, A.runWeightsVec arrivals j := by
  rw [DetFracAlg.totalWeight_eq_list_sum, list_sum_eq_fin_sum]
  let eFin : Fin (A.runWeights arrivals).length ≃ Fin arrivals.length :=
    finCongr (A.length_runWeights arrivals)
  rw [← Equiv.sum_comp eFin.symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [DetFracAlg.runWeightsVec_eq_getElem]
  rfl

/-- Pullback of a deterministic fractional online algorithm `A : DetFracAlg V` along an embedding
`ι : ℕ ↪ V`, proposing the exact admissible weights assigned by `A` on the embedded arrival
history. -/
noncomputable def pullbackFracAlg (ι : ℕ ↪ V) (A : DetFracAlg V) : DetFracAlg ℕ where
  choose hist _ e :=
    A.runWeightsVec (hist.map (·.map ι) ++ [e.map ι]) ⟨hist.length, by simp⟩

private theorem pullbackFracAlg_runWeights (ι : ℕ ↪ V) (A : DetFracAlg V)
    (arrivals : List (Finset ℕ)) :
    (pullbackFracAlg ι A).runWeights arrivals = A.runWeights (arrivals.map (·.map ι)) := by
  induction arrivals using List.reverseRecOn with
  | nil =>
    rw [List.map_nil, DetFracAlg.runWeights_nil, DetFracAlg.runWeights_nil]
  | append_singleton hist e ih =>
    rw [DetFracAlg.runWeights_append, DetFracAlg.runWeightsFrom_cons]
    dsimp only
    rw [DetFracAlg.runWeightsFrom_nil, ih]
    set histV := hist.map (·.map ι)
    set eV := e.map ι
    have hlenV : histV.length = hist.length := List.length_map _
    have hlast_idx : hist.length < (histV ++ [eV]).length := by simp [hlenV]
    set w := A.runWeightsVec (histV ++ [eV]) ⟨hist.length, hlast_idx⟩
    have hload : ∀ n : ℕ, (pullbackFracAlg ι A).runLoad hist n = A.runLoad histV (ι n) := by
      intro n
      rw [DetFracAlg.runLoad_eq_sum, DetFracAlg.runLoad_eq_sum]
      let eFin : Fin hist.length ≃ Fin histV.length := finCongr hlenV.symm
      rw [← Equiv.sum_comp eFin]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmem : n ∈ hist[j.1] ↔ ι n ∈ histV[j.1]'(by omega) := by
        simp [histV]
      have hwt : (pullbackFracAlg ι A).runWeightsVec hist j = A.runWeightsVec histV (eFin j) := by
        rw [DetFracAlg.runWeightsVec_eq_getElem, DetFracAlg.runWeightsVec_eq_getElem]
        simp only [eFin, finCongr_apply, Fin.val_cast]
        congr 1
      simp only [eFin, finCongr_apply, Fin.val_cast, hwt]
      by_cases hn : n ∈ hist[j.1]
      · have hn' : ι n ∈ histV[j.1]'(by omega) := hmem.mp hn
        simp [hn, hn']
      · have hn' : ι n ∉ histV[j.1]'(by omega) := fun h ↦ hn (hmem.mpr h)
        simp [hn, hn']
    have hfeas := isFractionalMatching_iff.mp (A.isFractionalMatching_runWeightsVec (histV ++ [eV]))
    have hw0 : 0 ≤ w := (hfeas.1 ⟨hist.length, hlast_idx⟩).1
    have hw1 : w ≤ 1 := (hfeas.1 ⟨hist.length, hlast_idx⟩).2
    have hprefix : ∀ j : Fin histV.length,
        A.runWeightsVec (histV ++ [eV]) ⟨j.1, by simp [Nat.lt_succ_of_lt j.2]⟩ =
          A.runWeightsVec histV j := by
      intro j
      rw [DetFracAlg.runWeightsVec_eq_getElem, DetFracAlg.runWeightsVec_eq_getElem]
      have happ := A.runWeights_append histV [eV]
      have hget : (A.runWeights (histV ++ [eV]))[j.1]'(by
            rw [DetFracAlg.length_runWeights]; simp [Nat.lt_succ_of_lt j.2]) =
          (A.runWeights histV ++ A.runWeightsFrom histV (A.runLoad histV) [eV])[j.1]'(by
            rw [← happ, DetFracAlg.length_runWeights]; simp [Nat.lt_succ_of_lt j.2]) := by
        congr 1
      rw [hget, List.getElem_append_left (by rw [DetFracAlg.length_runWeights]; exact j.2)]
    have hcap : ∀ n ∈ e, (pullbackFracAlg ι A).runLoad hist n + w ≤ 1 := by
      intro n hn
      rw [hload n, DetFracAlg.runLoad_eq_sum]
      have hbound := hfeas.2 (ι n)
      have hsplit :
          (∑ j : Fin (histV ++ [eV]).length,
              if ι n ∈ (histV ++ [eV])[j.1] then A.runWeightsVec (histV ++ [eV]) j else 0) =
            (∑ j : Fin histV.length,
              if ι n ∈ histV[j.1] then A.runWeightsVec histV j else 0) + w := by
        let eFin : Fin (histV.length + 1) ≃ Fin (histV ++ [eV]).length := finCongr (by simp)
        rw [← Equiv.sum_comp eFin, Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h1 : (histV ++ [eV])[j.1]'(by simp [Nat.lt_succ_of_lt j.2]) = histV[j.1] :=
            List.getElem_append_left j.2
          have h2 :
              A.runWeightsVec (histV ++ [eV]) (eFin j.castSucc) = A.runWeightsVec histV j := by
            convert hprefix j using 2
            ext
            rfl
          rw [h2]
          simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_castSucc, h1]
        · have hmemV : ι n ∈ eV := Finset.mem_map.mpr ⟨n, hn, rfl⟩
          have h1 : (histV ++ [eV])[histV.length]'(by simp) = eV := by simp
          have h2 : A.runWeightsVec (histV ++ [eV]) (eFin (Fin.last histV.length)) = w := by
            simp only [w]
            congr 1
            ext
            simp [eFin, hlenV]
          rw [h2]
          simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_last, h1, hmemV, ↓reduceIte]
      linarith
    have hstep :
        fracStep ((pullbackFracAlg ι A).runLoad hist) e
          ((pullbackFracAlg ι A).choose hist ((pullbackFracAlg ι A).runLoad hist) e) = w :=
      fracStep_eq_self hw0 hw1 hcap
    rw [hstep, List.map_append, List.map_singleton]
    have hAapp : A.runWeights (histV ++ [eV]) = A.runWeights histV ++ [w] := by
      rw [A.runWeights_append]
      congr 1
      have hlen1 : (A.runWeightsFrom histV (A.runLoad histV) [eV]).length = 1 :=
        A.length_runWeightsFrom _ _ [eV]
      refine List.ext_getElem (by simp [hlen1]) fun idx h1 h2 ↦ ?_
      have hidx0 : idx = 0 := by omega
      subst hidx0
      simp only [List.getElem_singleton]
      have hget : w = (A.runWeights histV ++
          A.runWeightsFrom histV (A.runLoad histV) [eV])[histV.length]'(by
            rw [← A.runWeights_append, DetFracAlg.length_runWeights]; simp) := by
        simp only [w, DetFracAlg.runWeightsVec_eq_getElem]
        have heq1 : (A.runWeights (histV ++ [eV]))[hist.length]'(by
              rw [DetFracAlg.length_runWeights]; exact hlast_idx) =
            (A.runWeights (histV ++ [eV]))[histV.length]'(by
              rw [DetFracAlg.length_runWeights]; simp) := by
          congr 1
          exact hlenV.symm
        rw [heq1]
        congr 1
        exact A.runWeights_append histV [eV]
      rw [hget, List.getElem_append_right (by rw [DetFracAlg.length_runWeights])]
      simp [DetFracAlg.length_runWeights]
    exact hAapp.symm

/-- Pulling back a `c`-competitive deterministic fractional online algorithm along an embedding
`ℕ ↪ V` yields a `c`-competitive deterministic fractional online algorithm on `ℕ`. -/
theorem isDetFracCompetitive_pullback {k : ℕ} {A : DetFracAlg V} {c : ℝ}
    (ι : ℕ ↪ V) (hcomp : IsDetFracCompetitive k A c) :
    IsDetFracCompetitive k (pullbackFracAlg ι A) c := by
  rw [isDetFracCompetitive_iff] at hcomp ⊢
  intro arrivals hu x hx
  set arrivalsV := arrivals.map (·.map ι)
  have huV : IsKUniform k arrivalsV := by
    rw [isKUniform_iff] at hu ⊢
    intro e he
    rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    rw [Finset.card_map]
    exact hu e₀ he₀
  let eFin : Fin arrivalsV.length ≃ Fin arrivals.length := finCongr (List.length_map _)
  let xV : Fin arrivalsV.length → ℝ := fun j ↦ x (eFin j)
  have hxV : IsFractionalMatching arrivalsV xV := by
    rw [isFractionalMatching_iff] at hx ⊢
    refine ⟨fun j ↦ hx.1 (eFin j), fun v ↦ ?_⟩
    by_cases hv : ∃ n : ℕ, ι n = v
    · rcases hv with ⟨n, rfl⟩
      have hsum :
          (∑ j : Fin arrivalsV.length, if ι n ∈ arrivalsV[j.1] then xV j else 0) =
            ∑ j : Fin arrivals.length, if n ∈ arrivals[j.1] then x j else 0 := by
        rw [← Equiv.sum_comp eFin.symm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmem : ι n ∈ arrivalsV[j.1]'(by simp [arrivalsV, j.2]) ↔ n ∈ arrivals[j.1] := by
          simp [arrivalsV]
        have hxV_eq : xV (eFin.symm j) = x j := by simp [xV]
        have hval_eq : (eFin.symm j).1 = j.1 := rfl
        rw [hxV_eq]
        simp only [hval_eq]
        by_cases hn : n ∈ arrivals[j.1]
        · simp [hn, hmem.mpr hn]
        · have hn' : ι n ∉ arrivalsV[j.1]'(by simp [arrivalsV, j.2]) := fun h ↦ hn (hmem.mp h)
          simp [hn, hn']
      rw [hsum]
      exact hx.2 n
    · have hzero : (∑ j : Fin arrivalsV.length, if v ∈ arrivalsV[j.1] then xV j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hj : j.1 < arrivals.length := by simpa [arrivalsV] using j.2
        have hnot : v ∉ arrivalsV[j.1] := by
          intro hmem
          have hmem' : v ∈ arrivals[j.1].map ι := by simpa [arrivalsV] using hmem
          rcases Finset.mem_map.mp hmem' with ⟨n, _, hn⟩
          exact hv ⟨n, hn⟩
        simp [hnot]
      rw [hzero]
      exact zero_le_one
  have hval : fracMatchingVal xV = fracMatchingVal x := by
    rw [fracMatchingVal_eq_sum, fracMatchingVal_eq_sum]
    exact Equiv.sum_comp eFin x
  have htot : (pullbackFracAlg ι A).totalWeight arrivals = A.totalWeight arrivalsV := by
    rw [DetFracAlg.totalWeight_eq_list_sum, DetFracAlg.totalWeight_eq_list_sum,
      pullbackFracAlg_runWeights]
  rw [htot, ← hval]
  exact hcomp arrivalsV huV xV hxV

end Pullback

/-! ### Combinatorial averaging and partitioning lemmas -/

section CombLemmas

private theorem exists_subset_avg_ge {α : Type*} (s : Finset α) (f : α → ℝ)
    {a : ℕ} (ha_pos : 0 < a) (ha_le : a ≤ s.card) :
    ∃ t ⊆ s, t.card = a ∧ (a : ℝ) * (∑ x ∈ s, f x) ≤ (s.card : ℝ) * (∑ x ∈ t, f x) := by
  classical
  let P := s.powersetCard a
  have hPne : P.Nonempty := Finset.powersetCard_nonempty.mpr ha_le
  obtain ⟨t, htP, htmax⟩ := P.exists_max_image (fun u ↦ ∑ x ∈ u, f x) hPne
  have hts : t ⊆ s := (Finset.mem_powersetCard.mp htP).1
  have htcard : t.card = a := (Finset.mem_powersetCard.mp htP).2
  refine ⟨t, hts, htcard, ?_⟩
  have hcnt : ∀ x ∈ s, (P.filter (x ∈ ·)).card = (s.card - 1).choose (a - 1) := by
    intro x hx
    have hbij : (P.filter (x ∈ ·)).card = ((s.erase x).powersetCard (a - 1)).card := by
      refine Finset.card_bij (fun u _ ↦ u.erase x) ?_ ?_ ?_
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huP, hxu⟩
        rcases Finset.mem_powersetCard.mp huP with ⟨hus, hucard⟩
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.erase_subset_erase x hus, by rw [Finset.card_erase_of_mem hxu, hucard]⟩
      · intro u₁ hu₁ u₂ hu₂ heq
        have hx₁ : x ∈ u₁ := (Finset.mem_filter.mp hu₁).2
        have hx₂ : x ∈ u₂ := (Finset.mem_filter.mp hu₂).2
        rw [← Finset.insert_erase hx₁, ← Finset.insert_erase hx₂, heq]
      · intro v hv
        rcases Finset.mem_powersetCard.mp hv with ⟨hvs, hvcard⟩
        have hxv : x ∉ v := fun h ↦ (Finset.mem_erase.mp (hvs h)).1 rfl
        refine ⟨insert x v, ?_, Finset.erase_insert hxv⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self x v⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyv
          · exact hx
          · exact Finset.mem_of_mem_erase (hvs hyv)
        · rw [Finset.card_insert_of_notMem hxv, hvcard]
          omega
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hx]
  have hdouble_gen : ∀ g : α → ℝ,
      (∑ u ∈ P, ∑ x ∈ u, g x) =
        (((s.card - 1).choose (a - 1) : ℕ) : ℝ) * ∑ x ∈ s, g x := by
    intro g
    have hrewrite : ∀ u ∈ P, (∑ x ∈ u, g x) = ∑ x ∈ s, if x ∈ u then g x else 0 := by
      intro u hu
      have hus : u ⊆ s := (Finset.mem_powersetCard.mp hu).1
      rw [← Finset.sum_filter]
      have hfilt : s.filter (· ∈ u) = u := by
        ext x
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hx ↦ hus hx
      rw [hfilt]
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt x hx]
  have hsum_le : (∑ u ∈ P, ∑ x ∈ u, f x) ≤ (P.card : ℝ) * ∑ x ∈ t, f x := by
    calc ∑ u ∈ P, ∑ x ∈ u, f x
        ≤ ∑ _u ∈ P, ∑ x ∈ t, f x := Finset.sum_le_sum fun u hu ↦ htmax u hu
      _ = (P.card : ℝ) * ∑ x ∈ t, f x := by rw [Finset.sum_const, nsmul_eq_mul]
  have hbinom : (s.card : ℝ) * (((s.card - 1).choose (a - 1) : ℕ) : ℝ) =
      (P.card : ℝ) * (a : ℝ) := by
    have h1 := hdouble_gen (fun _ ↦ (1 : ℝ))
    have hlhs : (∑ u ∈ P, ∑ _x ∈ u, (1 : ℝ)) = (P.card : ℝ) * (a : ℝ) := by
      have hterm : ∀ u ∈ P, (∑ _x ∈ u, (1 : ℝ)) = (a : ℝ) := fun u hu ↦ by
        simp [(Finset.mem_powersetCard.mp hu).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hrhs : ∑ _x ∈ s, (1 : ℝ) = (s.card : ℝ) := by simp
    rw [hlhs, hrhs] at h1
    linarith
  have hchoose_pos : (0 : ℝ) < (((s.card - 1).choose (a - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : a - 1 ≤ s.card - 1)
  have ha_posR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  rw [hdouble_gen f] at hsum_le
  have hmul := mul_le_mul_of_nonneg_left hsum_le ha_posR.le
  have hlhs : (a : ℝ) * ((((s.card - 1).choose (a - 1) : ℕ) : ℝ) * ∑ x ∈ s, f x) =
      (((s.card - 1).choose (a - 1) : ℕ) : ℝ) * ((a : ℝ) * ∑ x ∈ s, f x) := by ring
  have hrhs : (a : ℝ) * ((P.card : ℝ) * ∑ x ∈ t, f x) =
      (((s.card - 1).choose (a - 1) : ℕ) : ℝ) * ((s.card : ℝ) * ∑ x ∈ t, f x) := by
    calc (a : ℝ) * ((P.card : ℝ) * ∑ x ∈ t, f x)
        = ((P.card : ℝ) * (a : ℝ)) * ∑ x ∈ t, f x := by ring
      _ = ((s.card : ℝ) * (((s.card - 1).choose (a - 1) : ℕ) : ℝ)) * ∑ x ∈ t, f x := by
            rw [← hbinom]
      _ = (((s.card - 1).choose (a - 1) : ℕ) : ℝ) * ((s.card : ℝ) * ∑ x ∈ t, f x) := by ring
  rw [hlhs, hrhs] at hmul
  exact le_of_mul_le_mul_left hmul hchoose_pos

private theorem exists_partition_finset (U : Finset ℕ) {q m : ℕ} (hm : 0 < m)
    (hcard : U.card = q * m) :
    ∃ core : Fin q → Finset ℕ,
      (∀ j, (core j).card = m) ∧
      (∀ j, core j ⊆ U) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (core j₁) (core j₂)) ∧
      Finset.univ.biUnion core = U := by
  let L := U.toList
  have hLlen : L.length = q * m := by simp [L, hcard]
  have hLnodup : L.Nodup := U.nodup_toList
  let core : Fin q → Finset ℕ := fun j ↦ ((L.drop (j.1 * m)).take m).toFinset
  refine ⟨core, ?_, ?_, ?_, ?_⟩
  · intro j
    have hnodup_slice : ((L.drop (j.1 * m)).take m).Nodup := hLnodup.drop.take
    rw [List.toFinset_card_of_nodup hnodup_slice, List.length_take, List.length_drop, hLlen]
    have hle : j.1 * m + m ≤ q * m := by
      calc j.1 * m + m = (j.1 + 1) * m := by ring
        _ ≤ q * m := Nat.mul_le_mul_right m j.2
    omega
  · intro j v hv
    have hmemL : v ∈ L := List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hv))
    exact Finset.mem_toList.mp hmemL
  · intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have hm₁ : v ∈ (L.drop (j₁.1 * m)).take m := List.mem_toFinset.mp hv₁
    have hm₂ : v ∈ (L.drop (j₂.1 * m)).take m := List.mem_toFinset.mp hv₂
    obtain ⟨a, ha, hva⟩ := List.getElem_of_mem hm₁
    obtain ⟨b, hb, hvb⟩ := List.getElem_of_mem hm₂
    rw [List.length_take, List.length_drop, hLlen] at ha hb
    have ha_lt : a < m := by omega
    have hb_lt : b < m := by omega
    have hidx₁ : j₁.1 * m + a < L.length := by
      have : (j₁.1 + 1) * m ≤ q * m := Nat.mul_le_mul_right m j₁.2
      rw [hLlen]; nlinarith
    have hidx₂ : j₂.1 * m + b < L.length := by
      have : (j₂.1 + 1) * m ≤ q * m := Nat.mul_le_mul_right m j₂.2
      rw [hLlen]; nlinarith
    have hv₁' : L[j₁.1 * m + a]'hidx₁ = v := by
      rw [← hva, List.getElem_take, List.getElem_drop]
    have hv₂' : L[j₂.1 * m + b]'hidx₂ = v := by
      rw [← hvb, List.getElem_take, List.getElem_drop]
    have heq_idx : j₁.1 * m + a = j₂.1 * m + b :=
      (List.Nodup.getElem_inj_iff hLnodup).mp (hv₁'.trans hv₂'.symm)
    have hj_eq : j₁.1 = j₂.1 := by
      have h1 : (j₁.1 * m + a) / m = j₁.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt ha_lt, add_zero]
      have h2 : (j₂.1 * m + b) / m = j₂.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hb_lt, add_zero]
      rw [← h1, ← h2, heq_idx]
    exact hne (Fin.ext hj_eq)
  · ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      exact Finset.mem_toList.mp
        (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hj)))
    · intro hv
      have hvL : v ∈ L := Finset.mem_toList.mpr hv
      obtain ⟨idx, hidx, hvidx⟩ := List.getElem_of_mem hvL
      have hq : idx / m < q := by
        rw [Nat.div_lt_iff_lt_mul hm]
        rw [hLlen] at hidx
        exact hidx
      refine ⟨⟨idx / m, hq⟩, List.mem_toFinset.mpr ?_⟩
      have hrem : idx % m < m := Nat.mod_lt idx hm
      have hlen_slice : idx % m < ((L.drop (idx / m * m)).take m).length := by
        rw [List.length_take, List.length_drop, hLlen, Nat.lt_min]
        have hle : idx / m * m + m ≤ q * m := by
          have : (idx / m + 1) * m ≤ q * m := Nat.mul_le_mul_right m hq
          nlinarith
        exact ⟨hrem, by omega⟩
      refine List.mem_of_getElem (i := idx % m) (h := hlen_slice) ?_
      rw [List.getElem_take, List.getElem_drop]
      have hdivmod : idx / m * m + idx % m = idx := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod idx m
      simpa [hdivmod] using hvidx

end CombLemmas

/-! ### Repaired adaptive adversary with average-load telescoping -/

section Adversary

private noncomputable def advShrink (d : ℕ) : ℝ :=
  (d : ℝ) / (d + 1 : ℝ) - 1 / ((d ^ 2 : ℕ) : ℝ)

private theorem advShrink_pos {d : ℕ} (hd : 4 ≤ d) : 0 < advShrink d := by
  unfold advShrink
  have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hdsqpos : (0 : ℝ) < ((d ^ 2 : ℕ) : ℝ) := by positivity
  rw [sub_pos, div_lt_div_iff₀ hdsqpos hd1pos]
  push_cast
  nlinarith

private theorem advShrink_lt_one {d : ℕ} (hd : 4 ≤ d) : advShrink d < 1 := by
  unfold advShrink
  have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : (d : ℝ) / ((d : ℝ) + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h2 : (0 : ℝ) < 1 / ((d ^ 2 : ℕ) : ℝ) := by positivity
  linarith

private structure AdvState (A : DetFracAlg ℕ) (k d : ℕ) where
  steps : ℕ
  m : ℕ
  hm_pos : 0 < m
  hm_le : m ≤ k
  hm_geom : (k : ℝ) * (advShrink d) ^ steps ≤ (m : ℝ)
  U : Finset ℕ
  hU_card : U.card = d ^ 2 * m
  nextFresh : ℕ
  hU_lt : ∀ v ∈ U, v < nextFresh
  arrivals : List (Finset ℕ)
  harr_lt : ∀ e ∈ arrivals, ∀ v ∈ e, v < nextFresh
  harr_unif : IsKUniform k arrivals
  droppedIdx : Finset ℕ
  hdropped_lt : ∀ idx ∈ droppedIdx, idx < arrivals.length
  hdropped_card : steps * d ≤ droppedIdx.card
  activeIdx : Finset ℕ
  hactive_lt : ∀ idx ∈ activeIdx, idx < arrivals.length
  hactive_card : activeIdx.card = d ^ 2
  hdisj_idx : Disjoint droppedIdx activeIdx
  hmatch_disj :
    ∀ i₁ (h₁ : i₁ < arrivals.length), i₁ ∈ droppedIdx ∪ activeIdx →
      ∀ i₂ (h₂ : i₂ < arrivals.length), i₂ ∈ droppedIdx ∪ activeIdx →
        i₁ ≠ i₂ → Disjoint arrivals[i₁] arrivals[i₂]
  hdropped_disj_U :
    ∀ idx (h : idx < arrivals.length), idx ∈ droppedIdx → Disjoint arrivals[idx] U
  hpot :
    A.totalWeight arrivals ≤
      (((d ^ 2 : ℕ) : ℝ) / advShrink d) *
        ((∑ v ∈ U, A.runLoad arrivals v) / (U.card : ℝ))

private noncomputable def advInit (A : DetFracAlg ℕ) {k d : ℕ} (hk : 2 ≤ k) (hd : 4 ≤ d) :
    AdvState A k d := by
  let l := d ^ 2
  let edges : List (Finset ℕ) :=
    List.ofFn fun j : Fin l ↦ Finset.Ico (j.1 * k) (j.1 * k + k)
  let U0 : Finset ℕ := Finset.range (l * k)
  have hlen : edges.length = l := List.length_ofFn
  have hkpos : 0 < k := by omega
  have hlpos : 0 < l := by positivity
  have hU_card : U0.card = l * k := Finset.card_range _
  have hunif : IsKUniform k edges := by
    rw [isKUniform_iff]
    intro e he
    rcases List.mem_ofFn.mp he with ⟨j, rfl⟩
    simp
  have harr_lt : ∀ e ∈ edges, ∀ v ∈ e, v < l * k := by
    intro e he v hv
    rcases List.mem_ofFn.mp he with ⟨j, rfl⟩
    have hv' := Finset.mem_Ico.mp hv
    have : (j.1 + 1) * k ≤ l * k := Nat.mul_le_mul_right k j.2
    nlinarith
  have hmatch_disj :
      ∀ i₁ (h₁ : i₁ < edges.length), i₁ ∈ (∅ : Finset ℕ) ∪ Finset.range l →
        ∀ i₂ (h₂ : i₂ < edges.length), i₂ ∈ (∅ : Finset ℕ) ∪ Finset.range l →
          i₁ ≠ i₂ → Disjoint edges[i₁] edges[i₂] := by
    intro i₁ h₁ _ i₂ h₂ _ hne
    have hi₁ : i₁ < l := by omega
    have hi₂ : i₂ < l := by omega
    have he₁ : edges[i₁] = Finset.Ico (i₁ * k) (i₁ * k + k) := by simp [edges]
    have he₂ : edges[i₂] = Finset.Ico (i₂ * k) (i₂ * k + k) := by simp [edges]
    rw [he₁, he₂, Finset.disjoint_left]
    intro v hv₁ hv₂
    have h1 := Finset.mem_Ico.mp hv₁
    have h2 := Finset.mem_Ico.mp hv₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i₁ + 1) * k ≤ i₂ * k := Nat.mul_le_mul_right k hlt
      nlinarith
    · have : (i₂ + 1) * k ≤ i₁ * k := Nat.mul_le_mul_right k hgt
      nlinarith
  have hpot :
      A.totalWeight edges ≤
        ((l : ℝ) / advShrink d) * ((∑ v ∈ U0, A.runLoad edges v) / (U0.card : ℝ)) := by
    have hsum_U : ∑ v ∈ U0, A.runLoad edges v = (k : ℝ) * A.totalWeight edges := by
      have hswap :
          (∑ v ∈ U0, A.runLoad edges v) =
            ∑ j : Fin edges.length, (edges[j.1].card : ℝ) * A.runWeightsVec edges j := by
        simp_rw [DetFracAlg.runLoad_eq_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_filter]
        have hsub : edges[j.1] ⊆ U0 := fun v hv ↦
          Finset.mem_range.mpr (harr_lt _ (List.getElem_mem j.2) v hv)
        have hfilt : U0.filter (· ∈ edges[j.1]) = edges[j.1] := by
          ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hv ↦ hsub hv
        rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      have hcard_k : ∀ j : Fin edges.length, (edges[j.1].card : ℝ) = (k : ℝ) := fun j ↦ by
        exact_mod_cast (isKUniform_iff.mp hunif) _ (List.getElem_mem j.2)
      simp_rw [hcard_k]
      rw [← Finset.mul_sum, ← totalWeight_eq_sum_vec]
    have hUcardR : (U0.card : ℝ) = (l : ℝ) * (k : ℝ) := by
      rw [hU_card]; push_cast; rfl
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
    have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hlpos
    have hr_pos : 0 < advShrink d := advShrink_pos hd
    have hr_lt1 : advShrink d < 1 := advShrink_lt_one hd
    have htot_nn : 0 ≤ A.totalWeight edges := A.totalWeight_nonneg edges
    rw [hsum_U, hUcardR]
    have hsimp :
        ((l : ℝ) / advShrink d) * (((k : ℝ) * A.totalWeight edges) / ((l : ℝ) * (k : ℝ))) =
          A.totalWeight edges / advShrink d := by
      field_simp [hkR.ne', hlR.ne', hr_pos.ne']
    rw [hsimp]
    exact (le_div_iff₀ hr_pos).mpr (by nlinarith)
  exact
    { steps := 0
      m := k
      hm_pos := hkpos
      hm_le := le_rfl
      hm_geom := by simp
      U := U0
      hU_card := hU_card
      nextFresh := l * k
      hU_lt := fun v hv ↦ Finset.mem_range.mp hv
      arrivals := edges
      harr_lt := harr_lt
      harr_unif := hunif
      droppedIdx := ∅
      hdropped_lt := by simp
      hdropped_card := by simp
      activeIdx := Finset.range l
      hactive_lt := fun idx hidx ↦ by rw [hlen]; exact Finset.mem_range.mp hidx
      hactive_card := Finset.card_range l
      hdisj_idx := Finset.disjoint_empty_left _
      hmatch_disj := hmatch_disj
      hdropped_disj_U := by simp
      hpot := hpot }

private theorem exists_advStep {A : DetFracAlg ℕ} {k d : ℕ} (hd : 4 ≤ d)
    (s : AdvState A k d) (hm : d ^ 2 ≤ s.m) :
    ∃ s' : AdvState A k d, s'.m < s.m := by
  classical
  let l := d ^ 2
  let m' := (s.m * d) / (d + 1)
  have hm'_pos : 0 < m' := by
    refine Nat.div_pos ?_ (by omega)
    have : d ^ 2 * d ≥ d + 1 := by nlinarith
    nlinarith
  have hm'_lt : m' < s.m := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < d + 1)]
    have : 0 < s.m := s.hm_pos
    nlinarith
  have hm'_le_k : m' ≤ k := le_trans hm'_lt.le s.hm_le
  have hm'_lower : (s.m : ℝ) * advShrink d ≤ (m' : ℝ) := by
    have hdivmod : (d + 1) * m' + (s.m * d) % (d + 1) = s.m * d :=
      Nat.div_add_mod (s.m * d) (d + 1)
    have hmod_le : (s.m * d) % (d + 1) ≤ d :=
      Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    have hnat : (s.m : ℝ) * (d : ℝ) ≤ ((d : ℝ) + 1) * (m' : ℝ) + ((d : ℝ) + 1) := by
      have h1 : s.m * d ≤ (d + 1) * m' + (d + 1) := by omega
      exact_mod_cast h1
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hdiv : (s.m : ℝ) * (d : ℝ) / ((d : ℝ) + 1) - 1 ≤ (m' : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hd1]
      linarith
    have hm_ge : ((d ^ 2 : ℕ) : ℝ) ≤ (s.m : ℝ) := by exact_mod_cast hm
    have hdsq_pos : (0 : ℝ) < ((d ^ 2 : ℕ) : ℝ) := by positivity
    have hone_le : (1 : ℝ) ≤ (s.m : ℝ) / ((d ^ 2 : ℕ) : ℝ) := (one_le_div hdsq_pos).mpr hm_ge
    unfold advShrink
    have hsub : (s.m : ℝ) * ((d : ℝ) / ((d : ℝ) + 1) - 1 / ((d ^ 2 : ℕ) : ℝ)) =
        (s.m : ℝ) * (d : ℝ) / ((d : ℝ) + 1) - (s.m : ℝ) / ((d ^ 2 : ℕ) : ℝ) := by ring
    linarith
  let q := (l * s.m) / m'
  have hq_ge : l + d ≤ q := by
    rw [Nat.le_div_iff_mul_le hm'_pos]
    have hmul : m' * (d + 1) ≤ s.m * d := Nat.div_mul_le_self (s.m * d) (d + 1)
    have hl_eq : l + d = d * (d + 1) := by dsimp [l]; ring
    rw [hl_eq]
    calc d * (d + 1) * m' = d * (m' * (d + 1)) := by ring
      _ ≤ d * (s.m * d) := Nat.mul_le_mul_left d hmul
      _ = l * s.m := by dsimp [l]; ring
  have hl_le_q : l ≤ q := by omega
  have hl_pos : 0 < l := by dsimp [l]; positivity
  have hq_pos : 0 < q := by omega
  have hqm'_le : q * m' ≤ s.U.card := by
    rw [s.hU_card]
    exact Nat.div_mul_le_self (l * s.m) m'
  have hqm'_pos : 0 < q * m' := Nat.mul_pos hq_pos hm'_pos
  have hq_le_B : (q : ℝ) ≤ (l : ℝ) / advShrink d := by
    have hr_pos : 0 < advShrink d := advShrink_pos hd
    have hsm_pos : (0 : ℝ) < (s.m : ℝ) := by exact_mod_cast s.hm_pos
    have hqmR : (q : ℝ) * (m' : ℝ) ≤ (l : ℝ) * (s.m : ℝ) := by
      have : q * m' ≤ l * s.m := Nat.div_mul_le_self (l * s.m) m'
      exact_mod_cast this
    have h1 : (q : ℝ) * ((s.m : ℝ) * advShrink d) ≤ (l : ℝ) * (s.m : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hm'_lower (by positivity)) hqmR
    have h2 : (q : ℝ) * advShrink d ≤ (l : ℝ) := by
      have h1' : (q : ℝ) * advShrink d * (s.m : ℝ) ≤ (l : ℝ) * (s.m : ℝ) := by linarith
      exact le_of_mul_le_mul_right h1' hsm_pos
    exact (le_div_iff₀ hr_pos).mpr h2
  -- Step A: choose `U_keep ⊆ s.U` of size `q * m'` maximizing total current load.
  have hUkeep_ex := exists_subset_avg_ge s.U (A.runLoad s.arrivals) hqm'_pos hqm'_le
  let U_keep : Finset ℕ := Classical.choose hUkeep_ex
  have hUkeep_spec := Classical.choose_spec hUkeep_ex
  have hUkeep_sub : U_keep ⊆ s.U := hUkeep_spec.1
  have hUkeep_card : U_keep.card = q * m' := hUkeep_spec.2.1
  have hUkeep_avg :
      ((q * m' : ℕ) : ℝ) * (∑ v ∈ s.U, A.runLoad s.arrivals v) ≤
        (s.U.card : ℝ) * (∑ v ∈ U_keep, A.runLoad s.arrivals v) := hUkeep_spec.2.2
  -- Partition `U_keep` into `q` disjoint cores of size `m'`.
  have hpart_ex := exists_partition_finset U_keep hm'_pos hUkeep_card
  let core : Fin q → Finset ℕ := Classical.choose hpart_ex
  have hpart_spec := Classical.choose_spec hpart_ex
  have hcore_card : ∀ j, (core j).card = m' := hpart_spec.1
  have hcore_sub : ∀ j, core j ⊆ U_keep := hpart_spec.2.1
  have hcore_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (core j₁) (core j₂) := hpart_spec.2.2.1
  have hcore_union : Finset.univ.biUnion core = U_keep := hpart_spec.2.2.2
  -- Pad each `core j` with `k - m'` fresh vertices starting at `s.nextFresh`.
  let padSize := k - m'
  let pad : Fin q → Finset ℕ := fun j ↦
    Finset.Ico (s.nextFresh + j.1 * padSize) (s.nextFresh + j.1 * padSize + padSize)
  let R : List (Finset ℕ) := List.ofFn fun j : Fin q ↦ core j ∪ pad j
  let arrivals' := s.arrivals ++ R
  let nextFresh' := s.nextFresh + q * padSize
  have hR_len : R.length = q := List.length_ofFn
  have hcore_lt : ∀ j, ∀ v ∈ core j, v < s.nextFresh := fun j v hv ↦
    s.hU_lt v (hUkeep_sub (hcore_sub j hv))
  have hpad_ge : ∀ j, ∀ v ∈ pad j, s.nextFresh ≤ v := fun j v hv ↦ by
    have := (Finset.mem_Ico.mp hv).1; omega
  have hpad_lt : ∀ j, ∀ v ∈ pad j, v < nextFresh' := fun j v hv ↦ by
    have h1 := (Finset.mem_Ico.mp hv).2
    have h2 : (j.1 + 1) * padSize ≤ q * padSize := Nat.mul_le_mul_right padSize j.2
    dsimp [nextFresh']; nlinarith
  have hcore_pad_disj : ∀ j₁ j₂, Disjoint (core j₁) (pad j₂) := by
    intro j₁ j₂
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have h1 := hcore_lt j₁ v hv₁
    have h2 := hpad_ge j₂ v hv₂
    omega
  have hpad_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (pad j₁) (pad j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have h1 := Finset.mem_Ico.mp hv₁
    have h2 := Finset.mem_Ico.mp hv₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have : (j₁.1 + 1) * padSize ≤ j₂.1 * padSize := Nat.mul_le_mul_right padSize hlt
      nlinarith
    · have : (j₂.1 + 1) * padSize ≤ j₁.1 * padSize := Nat.mul_le_mul_right padSize hgt
      nlinarith
  have hR_disj : ∀ j₁ j₂ : Fin q, j₁ ≠ j₂ → Disjoint (core j₁ ∪ pad j₁) (core j₂ ∪ pad j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hcore_disj j₁ j₂ hne, hcore_pad_disj j₁ j₂⟩,
      ⟨(hcore_pad_disj j₂ j₁).symm, hpad_disj j₁ j₂ hne⟩⟩
  have hR_unif : IsKUniform k R := by
    rw [isKUniform_iff]
    intro e he
    rcases List.mem_ofFn.mp he with ⟨j, rfl⟩
    rw [Finset.card_union_of_disjoint (hcore_pad_disj j j), hcore_card j]
    simp only [pad, Nat.card_Ico, add_tsub_cancel_left]
    omega
  have harr'_unif : IsKUniform k arrivals' := by
    rw [isKUniform_iff]
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact (isKUniform_iff.mp s.harr_unif) e h1
    · exact (isKUniform_iff.mp hR_unif) e h2
  have harr'_lt : ∀ e ∈ arrivals', ∀ v ∈ e, v < nextFresh' := by
    intro e he v hv
    rcases List.mem_append.mp he with h1 | h2
    · have := s.harr_lt e h1 v hv
      dsimp [nextFresh']; omega
    · rcases List.mem_ofFn.mp h2 with ⟨j, rfl⟩
      rcases Finset.mem_union.mp hv with hc | hp
      · have := hcore_lt j v hc; dsimp [nextFresh']; omega
      · exact hpad_lt j v hp
  -- Step B: compute post-step loads on `U_keep`.
  have hload_Ukeep :
      ∀ (j : Fin q), ∀ v ∈ core j,
        A.runLoad arrivals' v =
          A.runLoad s.arrivals v +
            A.runWeightsVec arrivals' ⟨s.arrivals.length + j.1, by simp [arrivals', hR_len]⟩ := by
    intro j v hv
    rw [DetFracAlg.runLoad_eq_sum, DetFracAlg.runLoad_eq_sum]
    let eFin : Fin (s.arrivals.length + q) ≃ Fin arrivals'.length :=
      finCongr (by simp [arrivals', hR_len])
    rw [← Equiv.sum_comp eFin, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hgetE : arrivals'[i.1]'(by simp [arrivals', Nat.lt_add_right _ i.2]) = s.arrivals[i.1] :=
        List.getElem_append_left i.2
      have hgetW : A.runWeightsVec arrivals' (eFin (Fin.castAdd q i)) =
          A.runWeightsVec s.arrivals i := by
        rw [DetFracAlg.runWeightsVec_eq_getElem, DetFracAlg.runWeightsVec_eq_getElem]
        simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
        have happ := A.runWeights_append s.arrivals R
        have hget' : (A.runWeights arrivals')[i.1]'(by
              rw [DetFracAlg.length_runWeights]; simp [arrivals', Nat.lt_add_right _ i.2]) =
            (A.runWeights s.arrivals ++
              A.runWeightsFrom s.arrivals (A.runLoad s.arrivals) R)[i.1]'(by
                rw [← happ, DetFracAlg.length_runWeights]; simp [Nat.lt_add_right _ i.2]) := by
          congr 1
        rw [hget', List.getElem_append_left (by rw [DetFracAlg.length_runWeights]; exact i.2)]
      rw [hgetW]
      simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_castAdd, hgetE]
    · rw [Finset.sum_eq_single j]
      · have hgetE : arrivals'[s.arrivals.length + j.1]'(by simp [arrivals', hR_len]) =
            core j ∪ pad j := by
          simp [arrivals', R]
        have hmem : v ∈ core j ∪ pad j := Finset.mem_union_left _ hv
        simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_natAdd, hgetE, hmem, ↓reduceIte]
        congr 1
      · intro j' _ hjne
        have hgetE : arrivals'[s.arrivals.length + j'.1]'(by simp [arrivals', hR_len]) =
            core j' ∪ pad j' := by
          simp [arrivals', R]
        have hnot : v ∉ core j' ∪ pad j' := by
          intro hmem
          rcases Finset.mem_union.mp hmem with hc' | hp'
          · exact Finset.disjoint_left.mp (hcore_disj j j' hjne.symm) hv hc'
          · exact Finset.disjoint_left.mp (hcore_pad_disj j j') hv hp'
        simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_natAdd, hgetE, hnot, ↓reduceIte]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hΔALG_sum :
      A.totalWeight arrivals' - A.totalWeight s.arrivals =
        ∑ j : Fin q,
          A.runWeightsVec arrivals' ⟨s.arrivals.length + j.1, by simp [arrivals', hR_len]⟩ := by
    rw [totalWeight_eq_sum_vec, totalWeight_eq_sum_vec]
    let eFin : Fin (s.arrivals.length + q) ≃ Fin arrivals'.length :=
      finCongr (by simp [arrivals', hR_len])
    rw [← Equiv.sum_comp eFin, Fin.sum_univ_add]
    have hpre :
        (∑ i : Fin s.arrivals.length, A.runWeightsVec arrivals' (eFin (Fin.castAdd q i))) =
          ∑ i : Fin s.arrivals.length, A.runWeightsVec s.arrivals i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [DetFracAlg.runWeightsVec_eq_getElem, DetFracAlg.runWeightsVec_eq_getElem]
      simp only [eFin, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
      have happ := A.runWeights_append s.arrivals R
      have hget' : (A.runWeights arrivals')[i.1]'(by
            rw [DetFracAlg.length_runWeights]; simp [arrivals', Nat.lt_add_right _ i.2]) =
          (A.runWeights s.arrivals ++
            A.runWeightsFrom s.arrivals (A.runLoad s.arrivals) R)[i.1]'(by
              rw [← happ, DetFracAlg.length_runWeights]; simp [Nat.lt_add_right _ i.2]) := by
        congr 1
      rw [hget', List.getElem_append_left (by rw [DetFracAlg.length_runWeights]; exact i.2)]
    rw [hpre, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
  have hΔALG_nonneg : 0 ≤ A.totalWeight arrivals' - A.totalWeight s.arrivals := by
    rw [hΔALG_sum]
    have hfeas := isFractionalMatching_iff.mp (A.isFractionalMatching_runWeightsVec arrivals')
    exact Finset.sum_nonneg fun j _ ↦ (hfeas.1 _).1
  have hsum_Ukeep_after :
      (∑ v ∈ U_keep, A.runLoad arrivals' v) =
        (∑ v ∈ U_keep, A.runLoad s.arrivals v) +
          (m' : ℝ) * (A.totalWeight arrivals' - A.totalWeight s.arrivals) := by
    have hdisj_pw : ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint core :=
      fun j₁ _ j₂ _ hne ↦ hcore_disj j₁ j₂ hne
    rw [← hcore_union, Finset.sum_biUnion hdisj_pw, Finset.sum_biUnion hdisj_pw, hΔALG_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc ∑ v ∈ core j, A.runLoad arrivals' v
        = ∑ v ∈ core j, (A.runLoad s.arrivals v +
            A.runWeightsVec arrivals' ⟨s.arrivals.length + j.1, by simp [arrivals', hR_len]⟩) :=
          Finset.sum_congr rfl fun v hv ↦ hload_Ukeep j v hv
      _ = (∑ v ∈ core j, A.runLoad s.arrivals v) +
            ∑ _v ∈ core j,
              A.runWeightsVec arrivals' ⟨s.arrivals.length + j.1, by simp [arrivals', hR_len]⟩ :=
          Finset.sum_add_distrib
      _ = (∑ v ∈ core j, A.runLoad s.arrivals v) +
            (m' : ℝ) *
              A.runWeightsVec arrivals' ⟨s.arrivals.length + j.1, by simp [arrivals', hR_len]⟩ := by
          rw [Finset.sum_const, nsmul_eq_mul, hcore_card j]
  -- Step C: choose `chosen ⊆ Finset.univ` of size `l` maximizing post-step core load sum.
  have hchosen_ex := exists_subset_avg_ge (Finset.univ : Finset (Fin q))
    (fun j ↦ ∑ v ∈ core j, A.runLoad arrivals' v) hl_pos (by simpa using hl_le_q)
  let chosen : Finset (Fin q) := Classical.choose hchosen_ex
  have hchosen_spec := Classical.choose_spec hchosen_ex
  have hchosen_card : chosen.card = l := hchosen_spec.2.1
  have hchosen_avg :
      (l : ℝ) * (∑ j : Fin q, ∑ v ∈ core j, A.runLoad arrivals' v) ≤
        (q : ℝ) * (∑ j ∈ chosen, ∑ v ∈ core j, A.runLoad arrivals' v) := by
    simpa [chosen] using hchosen_spec.2.2
  let U' : Finset ℕ := chosen.biUnion core
  have hdisj_chosen : (chosen : Set (Fin q)).PairwiseDisjoint core :=
    fun j₁ _ j₂ _ hne ↦ hcore_disj j₁ j₂ hne
  have hU'_card : U'.card = l * m' := by
    rw [Finset.card_biUnion hdisj_chosen]
    simp [hcore_card, hchosen_card]
  have hU'_sub_U : U' ⊆ s.U := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨j, _, hvj⟩
    exact hUkeep_sub (hcore_sub j hvj)
  have hU'_lt : ∀ v ∈ U', v < nextFresh' := fun v hv ↦ by
    have := s.hU_lt v (hU'_sub_U hv); dsimp [nextFresh']; omega
  -- Average-load telescoping inequality.
  have hpot' :
      A.totalWeight arrivals' ≤
        ((l : ℝ) / advShrink d) * ((∑ v ∈ U', A.runLoad arrivals' v) / (U'.card : ℝ)) := by
    have hm'R : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'_pos
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_pos
    have hUcardR : (0 : ℝ) < (s.U.card : ℝ) := by
      rw [s.hU_card]; exact_mod_cast (Nat.mul_pos hl_pos s.hm_pos)
    have hqmR : (0 : ℝ) < (q : ℝ) * (m' : ℝ) := mul_pos hqR hm'R
    have hlm'R : (0 : ℝ) < (l : ℝ) * (m' : ℝ) := mul_pos hlR hm'R
    have hX_keep :
        (∑ v ∈ s.U, A.runLoad s.arrivals v) / (s.U.card : ℝ) ≤
          (∑ v ∈ U_keep, A.runLoad s.arrivals v) / ((q : ℝ) * (m' : ℝ)) := by
      rw [div_le_div_iff₀ hUcardR hqmR]
      have hcast : ((q * m' : ℕ) : ℝ) = (q : ℝ) * (m' : ℝ) := by push_cast; rfl
      rw [hcast] at hUkeep_avg
      linarith
    have hX_after :
        (∑ v ∈ U_keep, A.runLoad s.arrivals v) / ((q : ℝ) * (m' : ℝ)) +
            (A.totalWeight arrivals' - A.totalWeight s.arrivals) / (q : ℝ) =
          (∑ v ∈ U_keep, A.runLoad arrivals' v) / ((q : ℝ) * (m' : ℝ)) := by
      rw [hsum_Ukeep_after]
      field_simp [hqR.ne', hm'R.ne']
    have hsum_U'_eq : (∑ v ∈ U', A.runLoad arrivals' v) =
        ∑ j ∈ chosen, ∑ v ∈ core j, A.runLoad arrivals' v :=
      Finset.sum_biUnion hdisj_chosen
    have hsum_Ukeep_eq : (∑ v ∈ U_keep, A.runLoad arrivals' v) =
        ∑ j : Fin q, ∑ v ∈ core j, A.runLoad arrivals' v := by
      rw [← hcore_union]
      exact Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ hcore_disj j₁ j₂ hne
    have hX_chosen :
        (∑ v ∈ U_keep, A.runLoad arrivals' v) / ((q : ℝ) * (m' : ℝ)) ≤
          (∑ v ∈ U', A.runLoad arrivals' v) / (U'.card : ℝ) := by
      rw [hU'_card, show ((l * m' : ℕ) : ℝ) = (l : ℝ) * (m' : ℝ) by push_cast; rfl,
        div_le_div_iff₀ hqmR hlm'R, hsum_U'_eq, hsum_Ukeep_eq]
      have hmul := mul_le_mul_of_nonneg_right hchosen_avg hm'R.le
      linarith
    have hX_step :
        (∑ v ∈ s.U, A.runLoad s.arrivals v) / (s.U.card : ℝ) +
            (A.totalWeight arrivals' - A.totalWeight s.arrivals) / (q : ℝ) ≤
          (∑ v ∈ U', A.runLoad arrivals' v) / (U'.card : ℝ) := by
      linarith
    have hB_pos : 0 < (l : ℝ) / advShrink d := div_pos hlR (advShrink_pos hd)
    have hΔ_le :
        A.totalWeight arrivals' - A.totalWeight s.arrivals ≤
          ((l : ℝ) / advShrink d) *
            ((A.totalWeight arrivals' - A.totalWeight s.arrivals) / (q : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hqR]
      nlinarith [hq_le_B, hΔALG_nonneg]
    have hmul_step := mul_le_mul_of_nonneg_left hX_step hB_pos.le
    linarith [s.hpot, hΔ_le, hmul_step]
  -- Update offline matching indices: `droppedIdx' = droppedIdx ∪ D_{t+1}`, `activeIdx' = B_{t+1}`.
  let fIdx : Fin q → ℕ := fun j ↦ s.arrivals.length + j.1
  have hfIdx_inj : Function.Injective fIdx := fun j₁ j₂ h ↦ Fin.ext (by dsimp [fIdx] at h; omega)
  let newDropped : Finset ℕ := (Finset.univ \ chosen).image fIdx
  let newActive : Finset ℕ := chosen.image fIdx
  let droppedIdx' := s.droppedIdx ∪ newDropped
  have hdisj_old_new : Disjoint s.droppedIdx newDropped := by
    rw [Finset.disjoint_left]
    intro idx h1 h2
    have hlt := s.hdropped_lt idx h1
    rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
    dsimp [fIdx] at hlt
    omega
  have hdisj_new : Disjoint newDropped newActive := by
    rw [Finset.disjoint_left]
    intro idx h1 h2
    rcases Finset.mem_image.mp h1 with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j₂, hj₂, heq⟩
    have hj : j₁ = j₂ := hfIdx_inj heq.symm
    subst hj
    exact (Finset.mem_sdiff.mp hj₁).2 hj₂
  have hdisj_idx' : Disjoint droppedIdx' newActive := by
    rw [Finset.disjoint_union_left]
    refine ⟨?_, hdisj_new⟩
    rw [Finset.disjoint_left]
    intro idx h1 h2
    have hlt := s.hdropped_lt idx h1
    rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
    dsimp [fIdx] at hlt
    omega
  have hdropped_lt' : ∀ idx ∈ droppedIdx', idx < arrivals'.length := by
    intro idx hidx
    rcases Finset.mem_union.mp hidx with h1 | h2
    · have := s.hdropped_lt idx h1; simp [arrivals']; omega
    · rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
      have hj := j.2
      simp only [arrivals', List.length_append, hR_len, fIdx]
      omega
  have hactive_lt' : ∀ idx ∈ newActive, idx < arrivals'.length := by
    intro idx hidx
    rcases Finset.mem_image.mp hidx with ⟨j, _, rfl⟩
    have hj := j.2
    simp only [arrivals', List.length_append, hR_len, fIdx]
    omega
  have hdropped_card' : (s.steps + 1) * d ≤ droppedIdx'.card := by
    rw [Finset.card_union_of_disjoint hdisj_old_new, Finset.card_image_of_injective _ hfIdx_inj,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hchosen_card]
    have h1 := s.hdropped_card
    have h2 : d ≤ q - l := by omega
    nlinarith
  have hactive_card' : newActive.card = l := by
    rw [Finset.card_image_of_injective _ hfIdx_inj, hchosen_card]
  have hnew_edge_eq : ∀ j : Fin q,
      arrivals'[s.arrivals.length + j.1]'(by simp [arrivals', hR_len]) = core j ∪ pad j := by
    intro j
    simp [arrivals', R]
  have hdisj_old_R :
      ∀ idx (h : idx < s.arrivals.length), idx ∈ s.droppedIdx →
        ∀ j : Fin q, Disjoint s.arrivals[idx] (core j ∪ pad j) := by
    intro idx h hmem j
    rw [Finset.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · exact (s.hdropped_disj_U idx h hmem).mono_right (Finset.Subset.trans (hcore_sub j) hUkeep_sub)
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 := s.harr_lt _ (List.getElem_mem h) v hv1
      have h2 := hpad_ge j v hv2
      omega
  have hmatch_disj' :
      ∀ i₁ (h₁ : i₁ < arrivals'.length), i₁ ∈ droppedIdx' ∪ newActive →
        ∀ i₂ (h₂ : i₂ < arrivals'.length), i₂ ∈ droppedIdx' ∪ newActive →
          i₁ ≠ i₂ → Disjoint arrivals'[i₁] arrivals'[i₂] := by
    have hmem_union : ∀ idx, idx ∈ droppedIdx' ∪ newActive ↔
        idx ∈ s.droppedIdx ∨ ∃ j : Fin q, idx = s.arrivals.length + j.1 := by
      intro idx
      constructor
      · intro h
        rcases Finset.mem_union.mp h with h1 | h2
        · rcases Finset.mem_union.mp h1 with ho | hn
          · exact Or.inl ho
          · rcases Finset.mem_image.mp hn with ⟨j, _, rfl⟩
            exact Or.inr ⟨j, rfl⟩
        · rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
          exact Or.inr ⟨j, rfl⟩
      · rintro (ho | ⟨j, rfl⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ ho)
        · by_cases hj : j ∈ chosen
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
          · exact Finset.mem_union_left _
              (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩))
    intro i₁ h₁ hm₁ i₂ h₂ hm₂ hne
    rcases (hmem_union i₁).mp hm₁ with ho₁ | ⟨j₁, rfl⟩
    · have hi₁ : i₁ < s.arrivals.length := s.hdropped_lt i₁ ho₁
      have he₁ : arrivals'[i₁] = s.arrivals[i₁] := List.getElem_append_left hi₁
      rcases (hmem_union i₂).mp hm₂ with ho₂ | ⟨j₂, rfl⟩
      · have hi₂ : i₂ < s.arrivals.length := s.hdropped_lt i₂ ho₂
        have he₂ : arrivals'[i₂] = s.arrivals[i₂] := List.getElem_append_left hi₂
        rw [he₁, he₂]
        exact s.hmatch_disj i₁ hi₁ (Finset.mem_union_left _ ho₁) i₂ hi₂
          (Finset.mem_union_left _ ho₂) hne
      · rw [he₁, hnew_edge_eq j₂]
        exact hdisj_old_R i₁ hi₁ ho₁ j₂
    · rcases (hmem_union i₂).mp hm₂ with ho₂ | ⟨j₂, rfl⟩
      · have hi₂ : i₂ < s.arrivals.length := s.hdropped_lt i₂ ho₂
        have he₂ : arrivals'[i₂] = s.arrivals[i₂] := List.getElem_append_left hi₂
        rw [hnew_edge_eq j₁, he₂]
        exact (hdisj_old_R i₂ hi₂ ho₂ j₁).symm
      · have hjne : j₁ ≠ j₂ := fun heq ↦ hne (by subst heq; rfl)
        rw [hnew_edge_eq j₁, hnew_edge_eq j₂]
        exact hR_disj j₁ j₂ hjne
  have hdropped_disj_U' :
      ∀ idx (h : idx < arrivals'.length), idx ∈ droppedIdx' → Disjoint arrivals'[idx] U' := by
    intro idx h hmem
    rcases Finset.mem_union.mp hmem with ho | hn
    · have hi : idx < s.arrivals.length := s.hdropped_lt idx ho
      rw [List.getElem_append_left hi]
      exact (s.hdropped_disj_U idx hi ho).mono_right hU'_sub_U
    · rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
      have hjnot : j ∉ chosen := (Finset.mem_sdiff.mp hj).2
      dsimp only [fIdx]
      rw [hnew_edge_eq j, Finset.disjoint_union_left]
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_right]
        intro v hvU'
        rcases Finset.mem_biUnion.mp hvU' with ⟨j', hj', hvj'⟩
        have hjne : j ≠ j' := fun heq ↦ hjnot (heq ▸ hj')
        exact Finset.disjoint_right.mp (hcore_disj j j' hjne) hvj'
      · rw [Finset.disjoint_right]
        intro v hvU' hvp
        have h1 := s.hU_lt v (hU'_sub_U hvU')
        have h2 := hpad_ge j v hvp
        omega
  refine ⟨
    { steps := s.steps + 1
      m := m'
      hm_pos := hm'_pos
      hm_le := hm'_le_k
      hm_geom := by
        calc (k : ℝ) * (advShrink d) ^ (s.steps + 1)
            = ((k : ℝ) * (advShrink d) ^ s.steps) * advShrink d := by ring
          _ ≤ (s.m : ℝ) * advShrink d :=
              mul_le_mul_of_nonneg_right s.hm_geom (advShrink_pos hd).le
          _ ≤ (m' : ℝ) := hm'_lower
      U := U'
      hU_card := hU'_card
      nextFresh := nextFresh'
      hU_lt := hU'_lt
      arrivals := arrivals'
      harr_lt := harr'_lt
      harr_unif := harr'_unif
      droppedIdx := droppedIdx'
      hdropped_lt := hdropped_lt'
      hdropped_card := hdropped_card'
      activeIdx := newActive
      hactive_lt := hactive_lt'
      hactive_card := hactive_card'
      hdisj_idx := hdisj_idx'
      hmatch_disj := hmatch_disj'
      hdropped_disj_U := hdropped_disj_U'
      hpot := hpot' }, hm'_lt⟩

private theorem exists_advRun {A : DetFracAlg ℕ} {k d : ℕ} (hd : 4 ≤ d)
    (s : AdvState A k d) : ∃ s' : AdvState A k d, s'.m < d ^ 2 := by
  suffices ∀ n (s : AdvState A k d), s.m = n → ∃ s' : AdvState A k d, s'.m < d ^ 2 from
    this s.m s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hm_eq
    by_cases hge : d ^ 2 ≤ s.m
    · obtain ⟨s', hlt⟩ := exists_advStep hd s hge
      exact ih s'.m (hm_eq ▸ hlt) s' rfl
    · exact ⟨s, by omega⟩

private theorem advState_alg_le_bound {A : DetFracAlg ℕ} {k d : ℕ} (hd : 4 ≤ d)
    (s : AdvState A k d) :
    A.totalWeight s.arrivals ≤ ((d ^ 2 : ℕ) : ℝ) / advShrink d := by
  have hl_pos : (0 : ℝ) < ((d ^ 2 : ℕ) : ℝ) := by positivity
  have hB_pos : 0 < ((d ^ 2 : ℕ) : ℝ) / advShrink d := div_pos hl_pos (advShrink_pos hd)
  have hUcard_pos : (0 : ℝ) < (s.U.card : ℝ) := by
    rw [s.hU_card]; exact_mod_cast (Nat.mul_pos (by positivity) s.hm_pos)
  have havg_le_one : (∑ v ∈ s.U, A.runLoad s.arrivals v) / (s.U.card : ℝ) ≤ 1 := by
    rw [div_le_one hUcard_pos]
    calc ∑ v ∈ s.U, A.runLoad s.arrivals v
        ≤ ∑ _v ∈ s.U, (1 : ℝ) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [DetFracAlg.runLoad_eq_sum]
          exact (isFractionalMatching_iff.mp (A.isFractionalMatching_runWeightsVec s.arrivals)).2 v
      _ = (s.U.card : ℝ) := by simp
  calc A.totalWeight s.arrivals
      ≤ (((d ^ 2 : ℕ) : ℝ) / advShrink d) *
          ((∑ v ∈ s.U, A.runLoad s.arrivals v) / (s.U.card : ℝ)) := s.hpot
    _ ≤ (((d ^ 2 : ℕ) : ℝ) / advShrink d) * 1 :=
        mul_le_mul_of_nonneg_left havg_le_one hB_pos.le
    _ = ((d ^ 2 : ℕ) : ℝ) / advShrink d := mul_one _

private theorem advState_exists_opt_ge {A : DetFracAlg ℕ} {k d : ℕ} (s : AdvState A k d) :
    ∃ x : Fin s.arrivals.length → ℝ,
      IsFractionalMatching s.arrivals x ∧
      ((s.steps * d + d ^ 2 : ℕ) : ℝ) ≤ fracMatchingVal x := by
  let idxSet : Finset ℕ := s.droppedIdx ∪ s.activeIdx
  have hidx_lt : ∀ i ∈ idxSet, i < s.arrivals.length := by
    intro i hi
    rcases Finset.mem_union.mp hi with h1 | h2
    · exact s.hdropped_lt i h1
    · exact s.hactive_lt i h2
  let M : Finset (Fin s.arrivals.length) :=
    idxSet.attach.image fun i ↦ ⟨i.1, hidx_lt i.1 i.2⟩
  have hM_card : M.card = idxSet.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro a b hab
    exact Subtype.ext (congrArg Fin.val hab)
  have hM_match : IsEdgeMatching s.arrivals M := by
    rw [isEdgeMatching_iff]
    intro j₁ hj₁ j₂ hj₂ hne
    rcases Finset.mem_image.mp hj₁ with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp hj₂ with ⟨a₂, _, rfl⟩
    have hval_ne : a₁.1 ≠ a₂.1 := fun h ↦ hne (Fin.ext h)
    exact s.hmatch_disj a₁.1 (hidx_lt a₁.1 a₁.2) a₁.2 a₂.1 (hidx_lt a₂.1 a₂.2) a₂.2 hval_ne
  let x : Fin s.arrivals.length → ℝ := fun j ↦ if j ∈ M then 1 else 0
  refine ⟨x, hM_match.isFractionalMatching_indicator, ?_⟩
  have hval : fracMatchingVal x = (M.card : ℝ) := by
    rw [fracMatchingVal_eq_sum]
    simp [x]
  rw [hval, hM_card]
  have hcard_ge : s.steps * d + d ^ 2 ≤ idxSet.card := by
    rw [Finset.card_union_of_disjoint s.hdisj_idx, s.hactive_card]
    have := s.hdropped_card
    omega
  exact_mod_cast hcard_ge

/-- Non-asymptotic upper bound on the competitive ratio of any deterministic fractional online
algorithm `A : DetFracAlg ℕ`: for `k ≥ 2`, `d ≥ 4`, and `ln(d^2) < ln k`, `A` cannot achieve
competitive ratio `((1 + 1/d) / ((1 - 2/d)^2 * (1 - ln(d^2) / ln k))) / ln k`. -/
theorem advRun_ratio_bound (A : DetFracAlg ℕ) {k d : ℕ} (hk : 2 ≤ k) (hd : 4 ≤ d)
    (hlog_gt : Real.log ((d ^ 2 : ℕ) : ℝ) < Real.log (k : ℝ)) :
    ¬ IsDetFracCompetitive k A
      (((1 + 1 / (d : ℝ)) /
        ((1 - 2 / (d : ℝ)) ^ 2 * (1 - Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ)))) /
        Real.log (k : ℝ)) := by
  intro hcomp
  rw [isDetFracCompetitive_iff] at hcomp
  obtain ⟨s, hm_lt⟩ := exists_advRun hd (advInit A hk hd)
  obtain ⟨x, hx, hopt_ge⟩ := advState_exists_opt_ge s
  have halg_le : A.totalWeight s.arrivals ≤ ((d ^ 2 : ℕ) : ℝ) / advShrink d :=
    advState_alg_le_bound hd s
  have hr_pos : 0 < advShrink d := advShrink_pos hd
  have hr_lt1 : advShrink d < 1 := advShrink_lt_one hd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hdsq_pos : (0 : ℝ) < ((d ^ 2 : ℕ) : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hgeom_lt : (k : ℝ) * (advShrink d) ^ s.steps < ((d ^ 2 : ℕ) : ℝ) :=
    lt_of_le_of_lt s.hm_geom (by exact_mod_cast hm_lt)
  have hlog_step :
      Real.log (k : ℝ) - Real.log ((d ^ 2 : ℕ) : ℝ) <
        (s.steps : ℝ) * Real.log ((advShrink d)⁻¹) := by
    have h1 := Real.log_lt_log (mul_pos hk_pos (pow_pos hr_pos s.steps)) hgeom_lt
    rw [Real.log_mul hk_pos.ne' (pow_pos hr_pos s.steps).ne', Real.log_pow] at h1
    rw [Real.log_inv]
    linarith
  have hlog_inv_pos : 0 < Real.log ((advShrink d)⁻¹) :=
    Real.log_pos (one_lt_inv₀ hr_pos |>.mpr hr_lt1)
  have hlog_inv_le : Real.log ((advShrink d)⁻¹) ≤ (1 - advShrink d) / advShrink d := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr_pos)
    have h2 : (advShrink d)⁻¹ - 1 = (1 - advShrink d) / advShrink d := by
      field_simp [hr_pos.ne']
    linarith
  have hsteps_gt :
      (Real.log (k : ℝ) - Real.log ((d ^ 2 : ℕ) : ℝ)) / Real.log ((advShrink d)⁻¹) <
        (s.steps : ℝ) :=
    (div_lt_iff₀ hlog_inv_pos).mpr hlog_step
  have hopt_gt :
      (d : ℝ) * ((Real.log (k : ℝ) - Real.log ((d ^ 2 : ℕ) : ℝ)) / Real.log ((advShrink d)⁻¹)) <
        fracMatchingVal x := by
    have h1 : (s.steps : ℝ) * (d : ℝ) < ((s.steps * d + d ^ 2 : ℕ) : ℝ) := by
      push_cast; nlinarith
    have h2 := mul_lt_mul_of_pos_left hsteps_gt hd_pos
    linarith
  have h1_sub_r : 1 - advShrink d = 1 / ((d : ℝ) + 1) + 1 / ((d : ℝ) ^ 2) := by
    unfold advShrink
    push_cast
    field_simp [show (d : ℝ) + 1 ≠ 0 by linarith, hd_pos.ne']
    ring
  have hd_mul_1_sub_r : (d : ℝ) * (1 - advShrink d) ≤ 1 + 1 / (d : ℝ) := by
    rw [h1_sub_r]
    have h1 : (d : ℝ) * (1 / ((d : ℝ) + 1) + 1 / ((d : ℝ) ^ 2)) =
        (d : ℝ) / ((d : ℝ) + 1) + 1 / (d : ℝ) := by
      field_simp [show (d : ℝ) + 1 ≠ 0 by linarith, hd_pos.ne']
    have h2 : (d : ℝ) / ((d : ℝ) + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have hr_ge : 1 - 2 / (d : ℝ) ≤ advShrink d := by
    have h1 : 1 / ((d : ℝ) + 1) ≤ 1 / (d : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one hd_pos (by linarith)
    have h2 : 1 / ((d : ℝ) ^ 2) ≤ 1 / (d : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one hd_pos (by nlinarith)
    have htwo : 2 / (d : ℝ) = 1 / (d : ℝ) + 1 / (d : ℝ) := by ring
    linarith [h1_sub_r]
  have h1_sub_2d_pos : 0 < 1 - 2 / (d : ℝ) := by
    have : 2 / (d : ℝ) ≤ 2 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd4
    linarith
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hden_pos : 0 < 1 - Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ) := by
    rw [sub_pos, div_lt_one hlogk_pos]
    exact hlog_gt
  have hlog_diff_eq :
      Real.log (k : ℝ) - Real.log ((d ^ 2 : ℕ) : ℝ) =
        Real.log (k : ℝ) * (1 - Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ)) := by
    field_simp [hlogk_pos.ne']
  set c :=
    ((1 + 1 / (d : ℝ)) /
      ((1 - 2 / (d : ℝ)) ^ 2 * (1 - Real.log ((d ^ 2 : ℕ) : ℝ) / Real.log (k : ℝ)))) /
      Real.log (k : ℝ)
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  have hbound_c :
      ((d ^ 2 : ℕ) : ℝ) / advShrink d ≤
        c * ((d : ℝ) *
          ((Real.log (k : ℝ) - Real.log ((d ^ 2 : ℕ) : ℝ)) / Real.log ((advShrink d)⁻¹))) := by
    have hstep1 :
        ((d : ℝ) * (1 - advShrink d)) / (advShrink d) ^ 2 ≤
          (1 + 1 / (d : ℝ)) / (1 - 2 / (d : ℝ)) ^ 2 := by
      calc ((d : ℝ) * (1 - advShrink d)) / (advShrink d) ^ 2
          ≤ (1 + 1 / (d : ℝ)) / (advShrink d) ^ 2 :=
            div_le_div_of_nonneg_right hd_mul_1_sub_r (sq_nonneg _)
        _ ≤ (1 + 1 / (d : ℝ)) / (1 - 2 / (d : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1_sub_2d_pos)
              (sq_le_sq' (by linarith) hr_ge)
    have hstep2 :
        ((d : ℝ) / advShrink d) * Real.log ((advShrink d)⁻¹) ≤
          (1 + 1 / (d : ℝ)) / (1 - 2 / (d : ℝ)) ^ 2 := by
      calc ((d : ℝ) / advShrink d) * Real.log ((advShrink d)⁻¹)
          ≤ ((d : ℝ) / advShrink d) * ((1 - advShrink d) / advShrink d) :=
            mul_le_mul_of_nonneg_left hlog_inv_le (by positivity)
        _ = ((d : ℝ) * (1 - advShrink d)) / (advShrink d) ^ 2 := by ring
        _ ≤ (1 + 1 / (d : ℝ)) / (1 - 2 / (d : ℝ)) ^ 2 := hstep1
    have hstep3 :
        ((d ^ 2 : ℕ) : ℝ) / advShrink d =
          (((d : ℝ) / advShrink d) * Real.log ((advShrink d)⁻¹)) *
            ((d : ℝ) / Real.log ((advShrink d)⁻¹)) := by
      push_cast
      have hne : Real.log ((advShrink d)⁻¹) ≠ 0 := hlog_inv_pos.ne'
      have hcancel : Real.log ((advShrink d)⁻¹) * ((d : ℝ) / Real.log ((advShrink d)⁻¹)) =
          (d : ℝ) := mul_div_cancel₀ (d : ℝ) hne
      calc (d : ℝ) ^ 2 / advShrink d
          = ((d : ℝ) / advShrink d) * (d : ℝ) := by ring
        _ = ((d : ℝ) / advShrink d) *
              (Real.log ((advShrink d)⁻¹) * ((d : ℝ) / Real.log ((advShrink d)⁻¹))) := by
              rw [hcancel]
        _ = (((d : ℝ) / advShrink d) * Real.log ((advShrink d)⁻¹)) *
              ((d : ℝ) / Real.log ((advShrink d)⁻¹)) := by ring
    have hstep4 :
        c * ((d : ℝ) *
            ((Real.log (k : ℝ) - Real.log ((d ^ 2 : ℕ) : ℝ)) / Real.log ((advShrink d)⁻¹))) =
          ((1 + 1 / (d : ℝ)) / (1 - 2 / (d : ℝ)) ^ 2) *
            ((d : ℝ) / Real.log ((advShrink d)⁻¹)) := by
      dsimp [c]
      rw [hlog_diff_eq]
      field_simp [hlogk_pos.ne', hden_pos.ne', h1_sub_2d_pos.ne', hlog_inv_pos.ne']
    rw [hstep3, hstep4]
    exact mul_le_mul_of_nonneg_right hstep2 (by positivity)
  have hstrict : A.totalWeight s.arrivals < c * fracMatchingVal x := by
    calc A.totalWeight s.arrivals
        ≤ ((d ^ 2 : ℕ) : ℝ) / advShrink d := halg_le
      _ ≤ c * ((d : ℝ) *
            ((Real.log (k : ℝ) - Real.log ((d ^ 2 : ℕ) : ℝ)) / Real.log ((advShrink d)⁻¹))) :=
          hbound_c
      _ < c * fracMatchingVal x := mul_lt_mul_of_pos_left hopt_gt hc_pos
  have hcomp_s := hcomp s.arrivals s.harr_unif x hx
  linarith

end Adversary

end Papers.arxiv_2402_08775
