module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assaf Shani, "Generic dichotomy for
   homomorphisms for $E_0^\mathbb{N}$", arXiv:2408.01261, https://arxiv.org/abs/2408.01261v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BorelHomomorphism

import PaperLib.SetTheory.Descriptive.SuslinBaire
import TauCeti.Topology.Baire.BaireMeasurableMap

/-!
# Generic Dichotomy for Borel Homomorphisms from $E_0$

This module formalizes Section 2 of Assaf Shani, *"Generic dichotomy for homomorphisms for
$E_0^\mathbb{N}$"* (`arXiv:2408.01261v1`), proving the generic homomorphism dichotomy for
eventual equality `TauCeti.eZero` ($E_0$) on Cantor space `ℕ → Bool` toward arbitrary analytic
equivalence relations on Polish Borel spaces, together with Clemens primeness of $E_0$, using
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_01261.exists_borelHom_eZero_mem_of_not_eZero`: given any comeager set
  `C ⊆ (ℕ → Bool) × (ℕ → Bool)`, constructs a continuous (hence Borel) homomorphism
  `f : (ℕ → Bool) → (ℕ → Bool)` from `TauCeti.eZero` to `TauCeti.eZero` mapping every
  `TauCeti.eZero`-inequivalent pair `(x, y)` into `C`.
- `Papers.arxiv_2408_01261.mem_residual_preimage_class_iff_exists_mem_residual_comap_class`:
  pullback correspondence between comeager preimages of an `E`-class and comeager classes of the
  pullback equivalence relation `E.comap f`.
- `Papers.arxiv_2408_01261.eZero_dichotomy_of_extends`: every analytic equivalence relation on
  `ℕ → Bool` extending `TauCeti.eZero` either Borel-reduces `TauCeti.eZero` or has a comeager
  equivalence class.
- `Papers.arxiv_2408_01261.homom_dichotomy_eZero` and
  `Papers.arxiv_2408_01261.homom_dichotomy_eZero_comap`: for any analytic equivalence relation
  `E` on a Polish Borel space `Y`, either `TauCeti.eZero.BorelReducible E` or every Borel
  homomorphism `f : (ℕ → Bool) → Y` from `TauCeti.eZero` to `E` sends a comeager subset of
  `ℕ → Bool` into a single `E`-class.
- `Papers.arxiv_2408_01261.borelReducible_eZero_subtype_of_mem_residual`,
  `Papers.arxiv_2408_01261.isPrimeBorel_eZero`, and
  `Papers.arxiv_2408_01261.isRegularBorel_eZero`: `TauCeti.eZero` Borel-reduces to its
  restriction to any comeager set, hence `TauCeti.eZero` is prime and regular among Borel
  equivalence relations.
- Witness theorems validating both branches of the dichotomies on `Descriptive.eZeroNat`,
  `(⊥ : Setoid ℝ)`, and a two-class Borel equivalence relation on `ℕ → Bool` extending
  `TauCeti.eZero`.

## Source correspondence

- `main.tex` (`arXiv:2408.01261v1`):
  - Line 187 (`$E_0$ is prime`): `Papers.arxiv_2408_01261.isPrimeBorel_eZero`,
    `Papers.arxiv_2408_01261.isRegularBorel_eZero`.
  - `\label{thm: homom dichotomy E0}` (lines 200–206):
    `Papers.arxiv_2408_01261.homom_dichotomy_eZero`,
    `Papers.arxiv_2408_01261.homom_dichotomy_eZero_comap`.
  - Lines 217–218 (pullback equivalence):
    `Setoid.isBorelHom_iff_measurable_and_le_comap`,
    `Papers.arxiv_2408_01261.mem_residual_preimage_class_iff_exists_mem_residual_comap_class`,
    `Papers.arxiv_2408_01261.eZero_dichotomy_of_extends_of_homom_dichotomy`.
  - `\label{thm: E0 dichotomy of homoms}` (lines 219–225):
    `Papers.arxiv_2408_01261.eZero_dichotomy_of_extends`.
  - `\label{fact: E0 respecting splitting}` (lines 227–232):
    `Papers.arxiv_2408_01261.exists_borelHom_eZero_mem_of_not_eZero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_01261

open Filter Function MeasureTheory Set Topology

/-! ### 1. $E_0$-respecting splitting into a comeager set (`fact: E0 respecting splitting`) -/

section EZeroSplitting

private lemma exists_antitone_dense_open_iInter_subset
    {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {C : Set X} (hC : C ∈ residual X) :
    ∃ D : ℕ → Set X,
      (∀ r, IsOpen (D r)) ∧ (∀ r, Dense (D r)) ∧ (∀ r, D (r + 1) ⊆ D r) ∧ (⋂ r, D r) ⊆ C := by
  obtain ⟨G, hGC, ⟨S, hSo, hSc, rfl⟩, hGres⟩ := TauCeti.exists_isGδ_subset_mem_residual hC
  let S' : Set (Set X) := insert univ S
  obtain ⟨U, hU⟩ := (hSc.insert univ).exists_eq_range ⟨univ, mem_insert univ S⟩
  have hUmem : ∀ n, U n ∈ S' := fun n ↦ by dsimp [S']; rw [hU]; exact mem_range_self n
  have hUo : ∀ n, IsOpen (U n) := fun n ↦
    (mem_insert_iff.mp (hUmem n)).elim (fun h ↦ h ▸ isOpen_univ) (hSo _)
  have hUres : ∀ n, U n ∈ residual X := fun n ↦
    (mem_insert_iff.mp (hUmem n)).elim (fun h ↦ h ▸ univ_mem)
      fun hUS ↦ mem_of_superset hGres (sInter_subset_of_mem hUS)
  let D : ℕ → Set X := Nat.rec (U 0) fun r A ↦ A ∩ U (r + 1)
  have hDo : ∀ r, IsOpen (D r) := fun r ↦ by
    induction r with
    | zero => exact hUo 0
    | succ r ih => exact ih.inter (hUo (r + 1))
  have hDres : ∀ r, D r ∈ residual X := fun r ↦ by
    induction r with
    | zero => exact hUres 0
    | succ r ih => exact inter_mem ih (hUres (r + 1))
  refine ⟨D, hDo, fun r ↦ dense_of_mem_residual (hDres r), fun _ ↦ inter_subset_left, ?_⟩
  refine Subset.trans (fun x hx ↦ mem_sInter.mpr fun V hVS ↦ ?_) hGC
  obtain ⟨n, rfl⟩ := (show V ∈ range U from hU ▸ mem_insert_of_mem univ hVS)
  cases n with
  | zero => exact mem_iInter.mp hx 0
  | succ k => exact (mem_iInter.mp hx (k + 1)).2

private lemma exists_cylinder_prod_subset_of_isOpen
    {D : Set ((ℕ → Bool) × (ℕ → Bool))} (hD : IsOpen D)
    {x y : ℕ → Bool} (hxy : (x, y) ∈ D) (M₀ : ℕ) :
    ∃ N : ℕ, M₀ ≤ N ∧
      PiNat.wordCylinder (List.ofFn fun i : Fin N ↦ x i) ×ˢ
        PiNat.wordCylinder (List.ofFn fun i : Fin N ↦ y i) ⊆ D := by
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := isOpen_prod_iff.mp hD x y hxy
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hUo x hxU
  obtain ⟨J, v, hv, hJv⟩ := isOpen_pi_iff.mp hVo y hyV
  let N := max (I.sup id + 1) (max (J.sup id + 1) M₀)
  refine ⟨N, le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
  rw [← PiNat.reverse_res, PiNat.wordCylinder_reverse_res,
    ← PiNat.reverse_res, PiNat.wordCylinder_reverse_res]
  rintro ⟨x', y'⟩ ⟨hx', hy'⟩
  refine hUV ⟨hIu fun i hi ↦ ?_, hJv fun j hj ↦ ?_⟩
  · have hiN : i < N := lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
      (le_max_left _ _)
    rw [PiNat.mem_cylinder_iff.mp hx' i hiN]
    exact (hu i hi).2
  · have hjN : j < N := lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
      (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [PiNat.mem_cylinder_iff.mp hy' j hjN]
    exact (hv j hj).2

private lemma ofFn_eq_append_of_mem_wordCylinder
    {w : List Bool} {z : ℕ → Bool} {N : ℕ}
    (hz : z ∈ PiNat.wordCylinder w) (hle : w.length ≤ N) :
    (List.ofFn fun i : Fin N ↦ z i) =
      w ++ List.ofFn fun i : Fin (N - w.length) ↦ z (w.length + i) := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ _ ↦ ?_
  rw [List.getElem_ofFn]
  rcases lt_or_ge i w.length with hi | hi
  · rw [List.getElem_append_left hi]
    exact PiNat.mem_wordCylinder_iff.mp hz i hi
  · rw [List.getElem_append_right hi, List.getElem_ofFn]
    exact congrArg z (by simp; omega)

private lemma extendStageStep
    {D : Set ((ℕ → Bool) × (ℕ → Bool))} (hDo : IsOpen D) (hDd : Dense D)
    {r L : ℕ} (α : (Fin r → Bool) → List Bool) (hα : ∀ u, (α u).length = L) :
    ∃ a : Bool → List Bool, (a false).length = (a true).length ∧ 1 ≤ (a false).length ∧
      ∀ u v : Fin r → Bool, ∀ ξ ζ : Bool, ξ ≠ ζ →
        PiNat.wordCylinder (α u ++ a ξ) ×ˢ PiNat.wordCylinder (α v ++ a ζ) ⊆ D := by
  classical
  let Q := (Fin r → Bool) × (Fin r → Bool) × Bool × Bool
  suffices hfin : ∀ S : Finset Q, ∃ a : Bool → List Bool,
      (a false).length = (a true).length ∧ 1 ≤ (a false).length ∧
      ∀ q ∈ S, q.2.2.1 ≠ q.2.2.2 →
        PiNat.wordCylinder (α q.1 ++ a q.2.2.1) ×ˢ
          PiNat.wordCylinder (α q.2.1 ++ a q.2.2.2) ⊆ D by
    obtain ⟨a, hlen, hpos, hS⟩ := hfin Finset.univ
    exact ⟨a, hlen, hpos, fun u v ξ ζ hne ↦ hS (u, v, ξ, ζ) (Finset.mem_univ _) hne⟩
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨fun _ ↦ [false], rfl, le_rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert q S hq ih =>
    rcases q with ⟨u, v, ξ, ζ⟩
    obtain ⟨a, ha_len, ha_pos, hS⟩ := ih
    by_cases hne : ξ = ζ
    · refine ⟨a, ha_len, ha_pos, fun p hp hpne ↦ ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hpS
      · exact False.elim (hpne hne)
      · exact hS p hpS hpne
    · let M := (a false).length
      have ha_M : ∀ b : Bool, (a b).length = M := fun b ↦ by cases b <;> [rfl; exact ha_len.symm]
      let W₁ := PiNat.wordCylinder (α u ++ a ξ)
      let W₂ := PiNat.wordCylinder (α v ++ a ζ)
      obtain ⟨⟨x, y⟩, ⟨hxW, hyW⟩, hxyD⟩ := hDd.inter_open_nonempty (W₁ ×ˢ W₂)
        ((PiNat.isOpen_wordCylinder _).prod (PiNat.isOpen_wordCylinder _))
        ((PiNat.wordCylinder_nonempty _).prod (PiNat.wordCylinder_nonempty _))
      have hlen₁ : (α u ++ a ξ).length = L + M := by simp [hα u, ha_M ξ]
      have hlen₂ : (α v ++ a ζ).length = L + M := by simp [hα v, ha_M ζ]
      obtain ⟨N, hNM, hcyl⟩ := exists_cylinder_prod_subset_of_isOpen hDo hxyD (L + M)
      let b₁ := List.ofFn fun i : Fin (N - (L + M)) ↦ x (L + M + i)
      let b₂ := List.ofFn fun i : Fin (N - (L + M)) ↦ y (L + M + i)
      let a' : Bool → List Bool := fun b ↦ a b ++ if b = ξ then b₁ else b₂
      have hpref : ∀ b : Bool, a b <+: a' b := fun b ↦ List.prefix_append _ _
      have ha'_len : ∀ b : Bool, (a' b).length = M + (N - (L + M)) := fun b ↦ by
        simp only [a', List.length_append, ha_M b]
        split_ifs <;> simp [b₁, b₂]
      refine ⟨a', (ha'_len false).trans (ha'_len true).symm,
        ha_pos.trans (by rw [ha'_len false]; exact Nat.le_add_right _ _), fun p hp hpne ↦ ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hpS
      · have hL₁ : List.ofFn (fun i : Fin N ↦ x i) = α u ++ a' ξ := by
          have hx_app := ofFn_eq_append_of_mem_wordCylinder hxW (hlen₁ ▸ hNM)
          rw [hlen₁] at hx_app
          simpa [a', b₁, List.append_assoc] using hx_app
        have hL₂ : List.ofFn (fun i : Fin N ↦ y i) = α v ++ a' ζ := by
          have hy_app := ofFn_eq_append_of_mem_wordCylinder hyW (hlen₂ ▸ hNM)
          rw [hlen₂] at hy_app
          have hzx : ζ ≠ ξ := Ne.symm hne
          simpa [a', b₂, hzx, List.append_assoc] using hy_app
        rwa [← hL₁, ← hL₂]
      · have hcyl_sub : ∀ (w : List Bool) (b : Bool),
            PiNat.wordCylinder (w ++ a' b) ⊆ PiNat.wordCylinder (w ++ a b) := fun w b ↦ by
          obtain ⟨t, ht⟩ := hpref b
          rw [← ht, ← List.append_assoc]
          exact (List.prefix_append _ _).wordCylinder_subset
        exact Subset.trans (prod_mono (hcyl_sub _ _) (hcyl_sub _ _)) (hS p hpS hpne)

private def concatPrefix : ∀ {r : ℕ}, (Fin r → Bool → List Bool) → (Fin r → Bool) → List Bool
  | 0, _, _ => []
  | r + 1, s, u =>
      concatPrefix (fun i ↦ s i.castSucc) (fun i ↦ u i.castSucc) ++
        s (Fin.last r) (u (Fin.last r))

private lemma concatPrefix_length_eq {r : ℕ} (s : Fin r → Bool → List Bool)
    (hs : ∀ i : Fin r, (s i false).length = (s i true).length) (u v : Fin r → Bool) :
    (concatPrefix s u).length = (concatPrefix s v).length := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [concatPrefix, List.length_append]
    have h1 := ih (fun i ↦ s i.castSucc) (fun i ↦ hs i.castSucc)
      (fun i ↦ u i.castSucc) (fun i ↦ v i.castSucc)
    have h2 : (s (Fin.last r) (u (Fin.last r))).length =
        (s (Fin.last r) (v (Fin.last r))).length := by
      have h := hs (Fin.last r)
      cases u (Fin.last r) <;> cases v (Fin.last r) <;> simp [h]
    rw [h1, h2]

private def wordOfPrefix (step : ℕ → Bool → List Bool) (r : ℕ) (x : ℕ → Bool) : List Bool :=
  concatPrefix (fun i : Fin r ↦ step i.1) (fun i : Fin r ↦ x i.1)

private lemma wordOfPrefix_succ (step : ℕ → Bool → List Bool) (r : ℕ) (x : ℕ → Bool) :
    wordOfPrefix step (r + 1) x = wordOfPrefix step r x ++ step r (x r) := rfl

private lemma wordOfPrefix_prefix (step : ℕ → Bool → List Bool) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂)
    (x : ℕ → Bool) : wordOfPrefix step r₁ x <+: wordOfPrefix step r₂ x := by
  induction r₂, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k _ ih => exact ih.trans (List.prefix_append _ _)

private lemma length_wordOfPrefix_ge (step : ℕ → Bool → List Bool)
    (hpos : ∀ n b, 1 ≤ (step n b).length) (r : ℕ) (x : ℕ → Bool) :
    r ≤ (wordOfPrefix step r x).length := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    rw [wordOfPrefix_succ, List.length_append]
    exact Nat.add_le_add ih (hpos r (x r))

private def cumLen (step : ℕ → Bool → List Bool) (r : ℕ) : ℕ :=
  (wordOfPrefix step r (fun _ ↦ false)).length

private lemma length_wordOfPrefix_eq_cumLen (step : ℕ → Bool → List Bool)
    (hlen : ∀ n, (step n false).length = (step n true).length) (r : ℕ) (x : ℕ → Bool) :
    (wordOfPrefix step r x).length = cumLen step r :=
  concatPrefix_length_eq (fun i : Fin r ↦ step i.1) (fun i ↦ hlen i.1) _ _

private lemma cumLen_monotone (step : ℕ → Bool → List Bool) : Monotone (cumLen step) := by
  intro m n hmn
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact ih.trans (by simp [cumLen, wordOfPrefix_succ])

private lemma exists_cumLen_le_lt (step : ℕ → Bool → List Bool)
    (hpos : ∀ n b, 1 ≤ (step n b).length) (m : ℕ) :
    ∃ r : ℕ, cumLen step r ≤ m ∧ m < cumLen step (r + 1) := by
  suffices ∀ k : ℕ, m < cumLen step k → ∃ r : ℕ, cumLen step r ≤ m ∧ m < cumLen step (r + 1) from
    this (m + 1) (lt_of_lt_of_le (Nat.lt_succ_self m)
      (length_wordOfPrefix_ge step hpos (m + 1) _))
  intro k hk
  induction k with
  | zero => exact absurd hk (Nat.not_lt_zero m)
  | succ k ih =>
    by_cases hle : cumLen step k ≤ m
    · exact ⟨k, hle, hk⟩
    · exact ih (Nat.lt_of_not_ge hle)

private def limitWord (step : ℕ → Bool → List Bool) (x : ℕ → Bool) (m : ℕ) : Bool :=
  (wordOfPrefix step (m + 1) x)[m]?.getD false

private lemma limitWord_eq_getElem (step : ℕ → Bool → List Bool)
    (hpos : ∀ n b, 1 ≤ (step n b).length) {r m : ℕ} (x : ℕ → Bool)
    (hm : m < (wordOfPrefix step r x).length) :
    limitWord step x m = (wordOfPrefix step r x)[m] := by
  have hm1 : m < (wordOfPrefix step (m + 1) x).length :=
    lt_of_lt_of_le (Nat.lt_succ_self m) (length_wordOfPrefix_ge step hpos (m + 1) x)
  rw [limitWord, List.getElem?_eq_getElem hm1, Option.getD_some,
    (wordOfPrefix_prefix step (le_max_right r (m + 1)) x).getElem hm1,
    ← (wordOfPrefix_prefix step (le_max_left r (m + 1)) x).getElem hm]

private lemma limitWord_mem_wordCylinder (step : ℕ → Bool → List Bool)
    (hpos : ∀ n b, 1 ≤ (step n b).length) (r : ℕ) (x : ℕ → Bool) :
    limitWord step x ∈ PiNat.wordCylinder (wordOfPrefix step r x) :=
  PiNat.mem_wordCylinder_iff.mpr fun _ hi ↦ limitWord_eq_getElem step hpos x hi

private lemma continuous_limitWord (step : ℕ → Bool → List Bool) :
    Continuous (limitWord step) := by
  refine continuous_pi fun m ↦ ?_
  let evalCoord : (Fin (m + 1) → Bool) → Bool := fun u ↦
    (concatPrefix (fun i : Fin (m + 1) ↦ step i.1) u)[m]?.getD false
  change Continuous (evalCoord ∘ fun x : ℕ → Bool ↦ fun i : Fin (m + 1) ↦ x i.1)
  exact continuous_of_discreteTopology.comp (continuous_pi fun i ↦ continuous_apply i.1)

private lemma eZero_limitWord (step : ℕ → Bool → List Bool)
    (hlen : ∀ n, (step n false).length = (step n true).length)
    (hpos : ∀ n b, 1 ≤ (step n b).length) {x y : ℕ → Bool}
    (hxy : TauCeti.eZero x y) : TauCeti.eZero (limitWord step x) (limitWord step y) := by
  rw [TauCeti.eZero_iff, eventually_atTop] at hxy ⊢
  obtain ⟨N, hN⟩ := hxy
  refine ⟨cumLen step N, fun m hm ↦ ?_⟩
  obtain ⟨r, hr_le, hr_lt⟩ := exists_cumLen_le_lt step hpos m
  have hNr : N ≤ r := by
    by_contra hlt
    have hcontra : cumLen step (r + 1) ≤ cumLen step N :=
      cumLen_monotone step (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))
    omega
  have hlen_r : ∀ z : ℕ → Bool, (wordOfPrefix step r z).length ≤ m := fun z ↦ by
    simpa [length_wordOfPrefix_eq_cumLen step hlen] using hr_le
  have hlen_r1 : ∀ z : ℕ → Bool, m < (wordOfPrefix step (r + 1) z).length := fun z ↦ by
    simpa [length_wordOfPrefix_eq_cumLen step hlen] using hr_lt
  rw [limitWord_eq_getElem step hpos x (hlen_r1 x), limitWord_eq_getElem step hpos y (hlen_r1 y)]
  simp only [wordOfPrefix_succ, List.getElem_append_right (hlen_r x),
    List.getElem_append_right (hlen_r y), length_wordOfPrefix_eq_cumLen step hlen, hN r hNr]

private def StageSeq (r : ℕ) : Type :=
  { s : Fin r → Bool → List Bool //
    ∀ i : Fin r, (s i false).length = (s i true).length ∧ 1 ≤ (s i false).length }

private noncomputable def nextStageWord
    {D : ℕ → Set ((ℕ → Bool) × (ℕ → Bool))} (hDo : ∀ r, IsOpen (D r))
    (hDd : ∀ r, Dense (D r)) (r : ℕ) (st : StageSeq r) : Bool → List Bool :=
  (extendStageStep (hDo r) (hDd r) (concatPrefix st.1)
    (fun u ↦ concatPrefix_length_eq st.1 (fun i ↦ (st.2 i).1) u (fun _ ↦ false))).choose

private lemma nextStageWord_spec
    {D : ℕ → Set ((ℕ → Bool) × (ℕ → Bool))} (hDo : ∀ r, IsOpen (D r))
    (hDd : ∀ r, Dense (D r)) (r : ℕ) (st : StageSeq r) :
    let a := nextStageWord hDo hDd r st
    (a false).length = (a true).length ∧ 1 ≤ (a false).length ∧
      ∀ u v : Fin r → Bool, ∀ ξ ζ : Bool, ξ ≠ ζ →
        PiNat.wordCylinder (concatPrefix st.1 u ++ a ξ) ×ˢ
          PiNat.wordCylinder (concatPrefix st.1 v ++ a ζ) ⊆ D r :=
  (extendStageStep (hDo r) (hDd r) (concatPrefix st.1)
    (fun u ↦ concatPrefix_length_eq st.1 (fun i ↦ (st.2 i).1) u (fun _ ↦ false))).choose_spec

private noncomputable def buildStageSeq
    {D : ℕ → Set ((ℕ → Bool) × (ℕ → Bool))} (hDo : ∀ r, IsOpen (D r))
    (hDd : ∀ r, Dense (D r)) : (r : ℕ) → StageSeq r
  | 0 => ⟨Fin.elim0, fun i ↦ i.elim0⟩
  | r + 1 =>
    let st := buildStageSeq hDo hDd r
    let a := nextStageWord hDo hDd r st
    let ha := nextStageWord_spec hDo hDd r st
    ⟨fun i ↦ if h : i.1 < r then st.1 ⟨i.1, h⟩ else a, fun i ↦ by
      dsimp only; split_ifs with h <;> [exact st.2 ⟨i.1, h⟩; exact ⟨ha.1, ha.2.1⟩]⟩

/-- **Splitting Borel homomorphisms into a comeager pair set** (`fact: E0 respecting splitting`):
for every comeager subset `C ⊆ (ℕ → Bool) × (ℕ → Bool)`, there is a Borel homomorphism
`f : (ℕ → Bool) → (ℕ → Bool)` from `TauCeti.eZero` to `TauCeti.eZero` such that `(f x, f y) ∈ C`
whenever `¬ TauCeti.eZero x y`. -/
theorem exists_borelHom_eZero_mem_of_not_eZero
    {C : Set ((ℕ → Bool) × (ℕ → Bool))} (hC : C ∈ residual ((ℕ → Bool) × (ℕ → Bool))) :
    ∃ f : (ℕ → Bool) → (ℕ → Bool),
      TauCeti.eZero.IsBorelHom TauCeti.eZero f ∧
        ∀ ⦃x y : ℕ → Bool⦄, ¬ TauCeti.eZero x y → (f x, f y) ∈ C := by
  obtain ⟨D, hDo, hDd, hDanti, hDC⟩ := exists_antitone_dense_open_iInter_subset hC
  let build := buildStageSeq hDo hDd
  let step : ℕ → Bool → List Bool := fun r ↦ nextStageWord hDo hDd r (build r)
  have hbuild_eq : ∀ r (i : Fin r), (build r).1 i = step i.1 := by
    intro r
    induction r with
    | zero => intro i; exact i.elim0
    | succ r ih =>
      intro i
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with h | h
      · change (if h' : i.1 < r then (build r).1 ⟨i.1, h'⟩ else step r) = step i.1
        rw [dite_eq_left h]
        exact ih ⟨i.1, h⟩
      · change (if h' : i.1 < r then (build r).1 ⟨i.1, h'⟩ else step r) = step i.1
        rw [dite_eq_right (by omega), h]
  have hlen : ∀ n, (step n false).length = (step n true).length := fun n ↦
    (nextStageWord_spec hDo hDd n (build n)).1
  have hpos : ∀ n b, 1 ≤ (step n b).length := fun n b ↦ by
    have h := nextStageWord_spec hDo hDd n (build n)
    cases b <;> [exact h.2.1; exact h.1 ▸ h.2.1]
  have hD_step : ∀ r (u v : Fin r → Bool) (ξ ζ : Bool), ξ ≠ ζ →
      PiNat.wordCylinder (concatPrefix (fun j : Fin r ↦ step j.1) u ++ step r ξ) ×ˢ
        PiNat.wordCylinder (concatPrefix (fun j : Fin r ↦ step j.1) v ++ step r ζ) ⊆ D r := by
    intro r u v ξ ζ hne
    have hsub : (build r).1 = fun j : Fin r ↦ step j.1 := funext (hbuild_eq r)
    simpa [step, hsub] using (nextStageWord_spec hDo hDd r (build r)).2.2 u v ξ ζ hne
  refine ⟨limitWord step, ⟨(continuous_limitWord step).measurable,
    fun _ _ hxy ↦ eZero_limitWord step hlen hpos hxy⟩, fun x y hnot ↦ ?_⟩
  refine hDC (mem_iInter.mpr fun k ↦ ?_)
  have hfreq : ∃ r ≥ k, x r ≠ y r := by
    by_contra! hall
    exact hnot (TauCeti.eZero_iff.mpr (eventually_atTop.mpr ⟨k, hall⟩))
  obtain ⟨r, hkr, hrne⟩ := hfreq
  have hfx := limitWord_mem_wordCylinder step hpos (r + 1) x
  have hfy := limitWord_mem_wordCylinder step hpos (r + 1) y
  rw [wordOfPrefix_succ] at hfx hfy
  exact antitone_nat_of_succ_le hDanti hkr
    (hD_step r (fun i ↦ x i.1) (fun i ↦ y i.1) (x r) (y r) hrne ⟨hfx, hfy⟩)

end EZeroSplitting

/-! ### 2. Generic homomorphism dichotomies for $E_0$ -/

section HomomorphismDichotomies

/-- In a nonempty Baire space `X`, a map `f : X → Y` sends a comeager set into a single
`E`-equivalence class if and only if the pullback relation `E.comap f` has a comeager equivalence
class. -/
theorem mem_residual_preimage_class_iff_exists_mem_residual_comap_class
    {X Y : Type*} [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    {E : Setoid Y} {f : X → Y} :
    (∃ y : Y, {x : X | E (f x) y} ∈ residual X) ↔
      ∃ x₀ : X, {x : X | (E.comap f) x x₀} ∈ residual X := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x₀, hx₀⟩ := (dense_of_mem_residual hy).nonempty
    refine ⟨x₀, mem_of_superset hy fun x hx ↦ ?_⟩
    exact E.trans hx (E.symm hx₀)
  · rintro ⟨x₀, hx₀⟩
    exact ⟨f x₀, hx₀⟩

/-- **Generic dichotomy for extensions of $E_0$** (`thm: E0 dichotomy of homoms`): any analytic
equivalence relation `E` on `ℕ → Bool` extending `TauCeti.eZero` either Borel-reduces
`TauCeti.eZero` or possesses a comeager equivalence class. -/
theorem eZero_dichotomy_of_extends
    {E : Setoid (ℕ → Bool)}
    (hE : MeasureTheory.AnalyticSet {p : (ℕ → Bool) × (ℕ → Bool) | E p.1 p.2})
    (hExt : TauCeti.eZero ≤ E) :
    TauCeti.eZero.BorelReducible E ∨
      ∃ x₀ : ℕ → Bool, {y : ℕ → Bool | E x₀ y} ∈ residual (ℕ → Bool) := by
  by_cases hcls : ∃ x₀ : ℕ → Bool, {y : ℕ → Bool | E x₀ y} ∈ residual (ℕ → Bool)
  · exact Or.inr hcls
  · have hmeag : IsMeagre {p : (ℕ → Bool) × (ℕ → Bool) | E p.1 p.2} := by
      by_contra hnot
      obtain ⟨x₀, hx₀B, hx₀nm⟩ := hE.exists_not_isMeagre_fiber_of_not_isMeagre hnot
      have hinv : Quotient.mk TauCeti.eZero ⁻¹'
          (Quotient.mk TauCeti.eZero '' {y : ℕ → Bool | E x₀ y}) = {y : ℕ → Bool | E x₀ y} := by
        refine Subset.antisymm ?_ (subset_preimage_image _ _)
        rintro y ⟨z, hz, hrel⟩
        exact E.trans hz (hExt (Quotient.exact hrel))
      rcases TauCeti.isMeagre_or_mem_residual_of_eZero_invariant hx₀B hinv with hm | hr
      · exact hx₀nm hm
      · exact hcls ⟨x₀, hr⟩
    have hC : {p : (ℕ → Bool) × (ℕ → Bool) | E p.1 p.2}ᶜ ∈ residual ((ℕ → Bool) × (ℕ → Bool)) :=
      hmeag
    obtain ⟨f, hf, hnot_rel⟩ := exists_borelHom_eZero_mem_of_not_eZero hC
    refine Or.inl (Setoid.borelReducible_iff.mpr ⟨f, hf.measurable, fun x y ↦ ?_⟩)
    refine ⟨fun hxy ↦ hExt (hf.map_rel hxy), fun hfxy ↦ ?_⟩
    by_contra hne
    exact hnot_rel hne hfxy

/-- **Generic dichotomy for Borel homomorphisms from $E_0$** (`thm: homom dichotomy E0`): for any
analytic equivalence relation `E` on a Polish Borel space `Y`, either `TauCeti.eZero`
Borel-reduces to `E`, or every Borel homomorphism `f : (ℕ → Bool) → Y` from `TauCeti.eZero` to `E`
maps a comeager subset of `ℕ → Bool` into a single `E`-equivalence class. -/
theorem homom_dichotomy_eZero
    {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {E : Setoid Y} (hE : MeasureTheory.AnalyticSet {p : Y × Y | E p.1 p.2}) :
    TauCeti.eZero.BorelReducible E ∨
      ∀ ⦃f : (ℕ → Bool) → Y⦄, TauCeti.eZero.IsBorelHom E f →
        ∃ y : Y, {x : ℕ → Bool | E (f x) y} ∈ residual (ℕ → Bool) := by
  by_cases hred : TauCeti.eZero.BorelReducible E
  · exact Or.inl hred
  · refine Or.inr fun f hf ↦ ?_
    rcases eZero_dichotomy_of_extends (hE.comap_setoid_of_measurable hf.measurable)
        (Setoid.isBorelHom_iff_measurable_and_le_comap.mp hf).2 with hred' | ⟨x₀, hx₀⟩
    · exact False.elim (hred (Setoid.BorelReducible.of_comap hred' hf.measurable))
    · refine ⟨f x₀, mem_of_superset hx₀ fun x hx ↦ E.symm hx⟩

/-- Pullback-class formulation of `homom_dichotomy_eZero`, concluding a comeager class for
`E.comap f` whenever `¬ TauCeti.eZero.BorelReducible E`. -/
theorem homom_dichotomy_eZero_comap
    {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {E : Setoid Y} (hE : MeasureTheory.AnalyticSet {p : Y × Y | E p.1 p.2}) :
    TauCeti.eZero.BorelReducible E ∨
      ∀ ⦃f : (ℕ → Bool) → Y⦄, TauCeti.eZero.IsBorelHom E f →
        ∃ x₀ : ℕ → Bool, {x : ℕ → Bool | (E.comap f) x x₀} ∈ residual (ℕ → Bool) := by
  refine (homom_dichotomy_eZero hE).imp_right fun hall f hf ↦ ?_
  exact mem_residual_preimage_class_iff_exists_mem_residual_comap_class.mp (hall hf)

/-- Direct recovery of the extension dichotomy (`eZero_dichotomy_of_extends`) from the
homomorphism dichotomy (`homom_dichotomy_eZero`) via the identity map `id`, witnessing the
equivalence of the two formulations. -/
theorem eZero_dichotomy_of_extends_of_homom_dichotomy
    {E : Setoid (ℕ → Bool)} (hExt : TauCeti.eZero ≤ E)
    (hdich : TauCeti.eZero.BorelReducible E ∨
      ∀ ⦃f : (ℕ → Bool) → ℕ → Bool⦄, TauCeti.eZero.IsBorelHom E f →
        ∃ y : ℕ → Bool, {x : ℕ → Bool | E (f x) y} ∈ residual (ℕ → Bool)) :
    TauCeti.eZero.BorelReducible E ∨
      ∃ x₀ : ℕ → Bool, {y : ℕ → Bool | E x₀ y} ∈ residual (ℕ → Bool) := by
  refine hdich.imp_right fun hall ↦ ?_
  have hid : TauCeti.eZero.IsBorelHom E id :=
    Setoid.isBorelHom_iff_measurable_and_le_comap.mpr ⟨measurable_id, hExt⟩
  obtain ⟨x₀, hx₀⟩ := hall hid
  exact ⟨x₀, mem_of_superset hx₀ fun y hy ↦ E.symm hy⟩

end HomomorphismDichotomies

/-! ### 3. Primeness and regularity of $E_0$ (`eZero_dichotomy_prime_to`, `isPrimeBorel_eZero`) -/

section EZeroPrime

/-- For every comeager subset `C ⊆ ℕ → Bool`, `TauCeti.eZero` Borel-reduces to its restriction to
`C`. -/
theorem borelReducible_eZero_subtype_of_mem_residual
    {C : Set (ℕ → Bool)} (hC : C ∈ residual (ℕ → Bool)) :
    TauCeti.eZero.BorelReducible (TauCeti.eZero.comap (Subtype.val : C → ℕ → Bool)) := by
  let C' : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    (Prod.fst ⁻¹' C ∩ Prod.snd ⁻¹' C) ∩ {p : (ℕ → Bool) × (ℕ → Bool) | TauCeti.eZero p.1 p.2}ᶜ
  have hC' : C' ∈ residual ((ℕ → Bool) × (ℕ → Bool)) :=
    inter_mem (inter_mem (tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst hC)
      (tendsto_residual_of_isOpenMap continuous_snd isOpenMap_snd hC)) TauCeti.isMeagre_eZero
  obtain ⟨f, hf, hnot⟩ := exists_borelHom_eZero_mem_of_not_eZero hC'
  have hmem : ∀ x : ℕ → Bool, f x ∈ C := fun x ↦ by
    have hneq : ¬ TauCeti.eZero x (fun n ↦ !x n) := fun heq ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (TauCeti.eZero_iff.mp heq)
      exact Bool.not_ne_self (x N) (hN N le_rfl).symm
    exact (hnot hneq).1.1
  refine Setoid.borelReducible_iff.mpr
    ⟨fun x ↦ ⟨f x, hmem x⟩, hf.measurable.subtype_mk, fun x y ↦ ?_⟩
  refine ⟨fun hxy ↦ hf.map_rel hxy, fun hfxy ↦ ?_⟩
  by_contra hne
  exact (hnot hne).2 hfxy

/-- **Analytic primeness dichotomy for $E_0$ (Section 2)**: for every analytic equivalence relation
`E` on a Polish Borel space `Y`, either `TauCeti.eZero.BorelReducible E` or
`TauCeti.eZero.IsPrimeTo E`. -/
theorem eZero_dichotomy_prime_to
    {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {E : Setoid Y} (hE : MeasureTheory.AnalyticSet {p : Y × Y | E p.1 p.2}) :
    TauCeti.eZero.BorelReducible E ∨ TauCeti.eZero.IsPrimeTo E := by
  rcases homom_dichotomy_eZero hE with hred | hconst
  · exact Or.inl hred
  · refine Or.inr fun f hf ↦ ?_
    obtain ⟨y, hy⟩ := hconst hf
    exact ⟨y, borelReducible_eZero_subtype_of_mem_residual hy⟩

/-- **Eventual equality $E_0$ is prime among Borel equivalence relations**: for every Borel
equivalence relation `F` on a Polish Borel space `Y`, either `TauCeti.eZero.BorelReducible F` or
`TauCeti.eZero.IsPrimeTo F`. -/
theorem isPrimeBorel_eZero : TauCeti.eZero.IsPrimeBorel :=
  fun _ _ _ _ _ _ hF ↦ eZero_dichotomy_prime_to hF.measurableSet_setOf.analyticSet

/-- Eventual equality `TauCeti.eZero` is regular among Borel equivalence relations. -/
theorem isRegularBorel_eZero : TauCeti.eZero.IsRegularBorel :=
  isPrimeBorel_eZero.isRegularBorel

end EZeroPrime

/-! ### 4. Non-vacuity witnesses for both dichotomy branches -/

section BranchWitnesses

/-- Positive witness for the first branch of `homom_dichotomy_eZero`: `Descriptive.eZeroNat`
($E_0^{\mathbb{N}}$) has analytic graph, Borel-reduces `TauCeti.eZero`, and admits a Borel
homomorphism from `TauCeti.eZero` not mapping any comeager set into a single class. -/
theorem witness_homom_dichotomy_eZero_reducible :
    MeasureTheory.AnalyticSet
        {p : (ℕ → ℕ → Bool) × (ℕ → ℕ → Bool) | Descriptive.eZeroNat p.1 p.2} ∧
      TauCeti.eZero.BorelReducible Descriptive.eZeroNat ∧
      ¬ ∀ ⦃f : (ℕ → Bool) → ℕ → ℕ → Bool⦄,
          TauCeti.eZero.IsBorelHom Descriptive.eZeroNat f →
          ∃ y : ℕ → ℕ → Bool,
            {x : ℕ → Bool | Descriptive.eZeroNat (f x) y} ∈ residual (ℕ → Bool) := by
  refine ⟨Descriptive.analyticSet_eZeroNat,
    Descriptive.borelReducible_eZero_eZeroNat, fun hall ↦ ?_⟩
  let f : (ℕ → Bool) → ℕ → ℕ → Bool := fun x _ ↦ x
  have hf : TauCeti.eZero.IsBorelHom Descriptive.eZeroNat f :=
    ⟨Measurable.of_eval fun _ ↦ measurable_id, fun _ _ h _ ↦ h⟩
  obtain ⟨y, hy⟩ := hall hf
  have hsub : {x : ℕ → Bool | Descriptive.eZeroNat (f x) y} ⊆
      {x : ℕ → Bool | TauCeti.eZero (y 0) x} :=
    fun _ hx ↦ TauCeti.eZero.symm (hx 0)
  exact not_isMeagre_of_mem_residual hy ((TauCeti.countable_setOf_eZero (y 0)).isMeagre.mono hsub)

/-- Positive witness for the second branch of `homom_dichotomy_eZero`: equality `(⊥ : Setoid ℝ)`
has analytic graph, does not reduce `TauCeti.eZero`, and forces every Borel homomorphism
`TauCeti.eZero →_B (⊥ : Setoid ℝ)` to be constant on a comeager set. -/
theorem witness_homom_dichotomy_eZero_bot_real :
    MeasureTheory.AnalyticSet {p : ℝ × ℝ | (⊥ : Setoid ℝ) p.1 p.2} ∧
      ¬ TauCeti.eZero.BorelReducible (⊥ : Setoid ℝ) ∧
      ∀ ⦃f : (ℕ → Bool) → ℝ⦄, TauCeti.eZero.IsBorelHom (⊥ : Setoid ℝ) f →
        ∃ y : ℝ, {x : ℕ → Bool | f x = y} ∈ residual (ℕ → Bool) := by
  have hAn : MeasureTheory.AnalyticSet {p : ℝ × ℝ | (⊥ : Setoid ℝ) p.1 p.2} :=
    (isClosed_diagonal (X := ℝ)).analyticSet
  have hnot : ¬ TauCeti.eZero.BorelReducible (⊥ : Setoid ℝ) := fun h ↦
    TauCeti.not_isSmooth_of_borelReducible_eZero h (Setoid.isSmooth_bot_iff.mpr inferInstance)
  refine ⟨hAn, hnot, fun f hf ↦ ?_⟩
  rcases homom_dichotomy_eZero hAn with hred | hconst
  · exact False.elim (hnot hred)
  · exact hconst hf

/-- Non-trivial witness for the second branch of `eZero_dichotomy_of_extends`: the two-class
Borel equivalence relation on `ℕ → Bool` separating the `E₀`-class of `fun _ ↦ false` from its
complement is analytic, strictly extends `TauCeti.eZero`, is not `⊤`, does not Borel-reduce
`TauCeti.eZero`, and has a comeager equivalence class. -/
theorem witness_eZero_dichotomy_of_extends_two_class :
    ∃ E : Setoid (ℕ → Bool),
      MeasureTheory.AnalyticSet {p : (ℕ → Bool) × (ℕ → Bool) | E p.1 p.2} ∧
        TauCeti.eZero ≤ E ∧ E ≠ ⊤ ∧ ¬ TauCeti.eZero.BorelReducible E ∧
          ∃ x₀ : ℕ → Bool, {y : ℕ → Bool | E x₀ y} ∈ residual (ℕ → Bool) := by
  classical
  let A : Set (ℕ → Bool) := {y : ℕ → Bool | TauCeti.eZero (fun _ ↦ false) y}
  let E : Setoid (ℕ → Bool) :=
    { r := fun x y ↦ (x ∈ A ↔ y ∈ A)
      iseqv := ⟨fun _ ↦ Iff.rfl, Iff.symm, Iff.trans⟩ }
  have hA_count : A.Countable := TauCeti.countable_setOf_eZero (fun _ ↦ false)
  have hA_meas : MeasurableSet A := hA_count.measurableSet
  have hgraph : {p : (ℕ → Bool) × (ℕ → Bool) | E p.1 p.2} = (A ×ˢ A) ∪ (Aᶜ ×ˢ Aᶜ) := by
    ext ⟨x, y⟩; change (x ∈ A ↔ y ∈ A) ↔ _; simp only [mem_union, mem_prod, mem_compl_iff]; tauto
  have hAn : MeasureTheory.AnalyticSet {p : (ℕ → Bool) × (ℕ → Bool) | E p.1 p.2} :=
    hgraph ▸ ((hA_meas.prod hA_meas).union (hA_meas.compl.prod hA_meas.compl)).analyticSet
  have hExt : TauCeti.eZero ≤ E := fun x y hxy ↦
    ⟨fun hx ↦ TauCeti.eZero.trans hx hxy,
      fun hy ↦ TauCeti.eZero.trans hy (TauCeti.eZero.symm hxy)⟩
  have hnot_true : (fun _ ↦ true) ∉ A := fun h ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (TauCeti.eZero_iff.mp h)
    exact Bool.noConfusion (hN N le_rfl)
  have hne_top : E ≠ ⊤ := fun htop ↦ by
    have hrel : E (fun _ ↦ false) (fun _ ↦ true) := htop ▸ trivial
    exact hnot_true (hrel.mp (TauCeti.eZero.refl _))
  have hnot_red : ¬ TauCeti.eZero.BorelReducible E := by
    let g : (ℕ → Bool) → ℕ → Bool := fun x ↦
      if x ∈ A then (fun _ ↦ true) else (fun _ ↦ false)
    have hsmooth : E.IsSmooth := Setoid.isSmooth_iff.mpr ⟨g,
      Measurable.ite hA_meas measurable_const measurable_const, fun x y ↦ by
        change (x ∈ A ↔ y ∈ A) ↔ g x = g y; dsimp [g]
        by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy, funext_iff]⟩
    exact fun hred ↦ TauCeti.not_isSmooth_of_borelReducible_eZero hred hsmooth
  have hres : {y : ℕ → Bool | E (fun _ ↦ true) y} ∈ residual (ℕ → Bool) := by
    have heq : {y : ℕ → Bool | E (fun _ ↦ true) y} = Aᶜ := by
      ext y; change ((fun _ ↦ true) ∈ A ↔ y ∈ A) ↔ y ∉ A; simp [hnot_true]
    exact heq ▸ hA_count.isMeagre
  exact ⟨E, hAn, hExt, hne_top, hnot_red, fun _ ↦ true, hres⟩

end BranchWitnesses

end Papers.arxiv_2408_01261
