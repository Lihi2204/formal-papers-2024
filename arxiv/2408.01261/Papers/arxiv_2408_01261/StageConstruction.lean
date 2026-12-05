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

import TauCeti.Topology.Baire.BaireMeasurableMap
import TauCeti.Topology.Instances.CantorSpace

/-!
# Stagewise Tree Construction of Generically Splitting Homomorphisms on $E_0^\mathbb{N}$

This module formalizes the inductive finite-tree stage construction from Section 3.3 of
arXiv:2408.01261v1 (`subsec: main construction`, Remark 3.4, and Claim 3.5), producing continuous
Borel homomorphisms $\alpha_n \colon (2^{n+1})^\mathbb{N} \to 2^\mathbb{N}$ and
$f \colon (2^\mathbb{N})^\mathbb{N} \to (2^\mathbb{N})^\mathbb{N}$ satisfying
$f(x)(n) = \alpha_n(x \restriction (n+1))$ and hitting an arbitrary sequence of comeager tuple
targets $D_{k,m} \subseteq (2^\mathbb{N})^k \times ((2^\mathbb{N})^2)^{m-k}$, using standard Lean
axioms.
-/

public section

open Filter Function Set Topology PiNat

namespace Papers.arxiv_2408_01261

/-! ### 1. Polishness, coordinate transpose, and $E_0^k$ bridging -/

/-- Every countable product of Cantor spaces `I → ℕ → Bool` is a Polish space. -/
theorem polishSpace_pi_cantor (I : Type*) [Countable I] : PolishSpace (I → ℕ → Bool) :=
  (Homeomorph.piCurry : (I × ℕ → Bool) ≃ₜ (I → ℕ → Bool)).symm.isClosedEmbedding.polishSpace

/-- Coordinate-transpose homeomorphism `(I → ℕ → Bool) ≃ₜ (ℕ → I → Bool)`. -/
def transposeCantor (I : Type*) : (I → ℕ → Bool) ≃ₜ (ℕ → I → Bool) where
  toFun u r i := u i r
  invFun v i r := v r i
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun _ ↦ continuous_pi fun _ ↦
    (continuous_apply _).comp (continuous_apply _)
  continuous_invFun := continuous_pi fun _ ↦ continuous_pi fun _ ↦
    (continuous_apply _).comp (continuous_apply _)

lemma transposeCantor_def (I : Type*) :
    (transposeCantor I : (I → ℕ → Bool) → (ℕ → I → Bool)) = fun u r i ↦ u i r := by rfl

@[simp, grind =] lemma transposeCantor_apply {I : Type*} (u : I → ℕ → Bool) (r : ℕ) (i : I) :
    transposeCantor I u r i = u i r := by rfl

@[simp, grind =] lemma transposeCantor_symm_apply {I : Type*} (v : ℕ → I → Bool) (i : I) (r : ℕ) :
    (transposeCantor I).symm v i r = v r i := by rfl

/-- Measurability of `transposeCantor I`. -/
@[fun_prop] theorem measurable_transposeCantor (I : Type*) : Measurable (transposeCantor I) :=
  measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun i ↦
    (measurable_pi_apply r).comp (measurable_pi_apply i)

/-- Measurability of `(transposeCantor I).symm`. -/
@[fun_prop] theorem measurable_transposeCantor_symm (I : Type*) :
    Measurable (transposeCantor I).symm :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun r ↦
    (measurable_pi_apply i).comp (measurable_pi_apply r)

/-- Eventual equality on `ℕ → Fin k → Bool` corresponds under `transposeCantor (Fin k)` to the
finite product relation `Descriptive.eZeroFin k`. -/
theorem germSetoid_transposeCantor_iff {k : ℕ} {u v : Fin k → ℕ → Bool} :
    Filter.germSetoid Filter.atTop (Fin k → Bool)
        (transposeCantor (Fin k) u) (transposeCantor (Fin k) v) ↔
      Descriptive.eZeroFin k u v := by
  change (∀ᶠ r in Filter.atTop, (fun i : Fin k ↦ u i r) = (fun i : Fin k ↦ v i r)) ↔
    ∀ i : Fin k, TauCeti.eZero (u i) (v i)
  simp only [funext_iff, eventually_all, TauCeti.eZero_iff]

/-- A map `(ℕ → Fin k → Bool) → (ℕ → Bool)` is a Borel homomorphism from eventual equality to
`TauCeti.eZero` iff its precomposition with `transposeCantor (Fin k)` is a Borel homomorphism
from `Descriptive.eZeroFin k` to `TauCeti.eZero`. -/
theorem isBorelHom_germSetoid_iff_eZeroFin {k : ℕ} {g : (ℕ → Fin k → Bool) → (ℕ → Bool)} :
    (Filter.germSetoid Filter.atTop (Fin k → Bool)).IsBorelHom TauCeti.eZero g ↔
      (Descriptive.eZeroFin k).IsBorelHom TauCeti.eZero (g ∘ transposeCantor (Fin k)) := by
  refine ⟨fun hg ↦ ⟨hg.measurable.comp (measurable_transposeCantor _), fun _ _ huv ↦
    hg.map_rel (germSetoid_transposeCantor_iff.mpr huv)⟩, fun hg ↦ ⟨?_, fun a b hab ↦ ?_⟩⟩
  · rw [show g = (g ∘ transposeCantor (Fin k)) ∘ (transposeCantor (Fin k)).symm by ext z n; simp]
    exact hg.measurable.comp (measurable_transposeCantor_symm _)
  · have huv : Descriptive.eZeroFin k
        ((transposeCantor (Fin k)).symm a) ((transposeCantor (Fin k)).symm b) :=
      germSetoid_transposeCantor_iff.mp (by simpa using hab)
    simpa using hg.map_rel huv

/-! ### 2. Stage evaluation tuples, projections, and $E_0$-avoiding reductions -/

/-- Canonical stage evaluation tuple projecting `(u, v)` to its prefix on `Fin k` and pairs on
`Fin (m - k)`. -/
def evalStageTuple (k m : ℕ) (u v : ℕ → ℕ → Bool) :
    (Fin k → ℕ → Bool) × (Fin (m - k) → (ℕ → Bool) × (ℕ → Bool)) :=
  (fun i ↦ u i.1, fun i ↦ (u (k + i.1), v (k + i.1)))

lemma evalStageTuple_def (k m : ℕ) (u v : ℕ → ℕ → Bool) :
    evalStageTuple k m u v = (fun i ↦ u i.1, fun i ↦ (u (k + i.1), v (k + i.1))) := by rfl

@[simp, grind =] lemma evalStageTuple_fst (k m : ℕ) (u v : ℕ → ℕ → Bool) :
    (evalStageTuple k m u v).1 = fun i ↦ u i.1 := by rfl

@[simp, grind =] lemma evalStageTuple_snd (k m : ℕ) (u v : ℕ → ℕ → Bool) :
    (evalStageTuple k m u v).2 = fun i ↦ (u (k + i.1), v (k + i.1)) := by rfl

/-- Coordinate projection of stage tuples from `r` down to `m ≤ r`. -/
def projStageTuple (k m r : ℕ) (hmr : m ≤ r)
    (p : (Fin k → ℕ → Bool) × (Fin (r - k) → (ℕ → Bool) × (ℕ → Bool))) :
    (Fin k → ℕ → Bool) × (Fin (m - k) → (ℕ → Bool) × (ℕ → Bool)) :=
  (p.1, fun i ↦ p.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le_sub_right hmr k)⟩)

lemma projStageTuple_def (k m r : ℕ) (hmr : m ≤ r) :
    projStageTuple k m r hmr = fun p ↦
      (p.1, fun i ↦ p.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le_sub_right hmr k)⟩) := by rfl

@[simp, grind =] lemma projStageTuple_fst (k m r : ℕ) (hmr : m ≤ r)
    (p : (Fin k → ℕ → Bool) × (Fin (r - k) → (ℕ → Bool) × (ℕ → Bool))) :
    (projStageTuple k m r hmr p).1 = p.1 := by rfl

@[simp, grind =] lemma projStageTuple_snd (k m r : ℕ) (hmr : m ≤ r)
    (p : (Fin k → ℕ → Bool) × (Fin (r - k) → (ℕ → Bool) × (ℕ → Bool))) :
    (projStageTuple k m r hmr p).2 =
      fun i ↦ p.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le_sub_right hmr k)⟩ := by rfl

@[simp] lemma projStageTuple_evalStageTuple (k m r : ℕ) (hmr : m ≤ r) (u v : ℕ → ℕ → Bool) :
    projStageTuple k m r hmr (evalStageTuple k r u v) = evalStageTuple k m u v := by rfl

/-- Stage-tuple projections are continuous. -/
@[fun_prop] theorem continuous_projStageTuple (k m r : ℕ) (hmr : m ≤ r) :
    Continuous (projStageTuple k m r hmr) :=
  continuous_fst.prodMk <| continuous_pi fun i ↦ (continuous_apply (⟨i.1,
    Nat.lt_of_lt_of_le i.2 (Nat.sub_le_sub_right hmr k)⟩ : Fin (r - k))).comp continuous_snd

private lemma isOpenMap_finRestrict {Z : Type*} [TopologicalSpace Z] {a b : ℕ} (hab : a ≤ b) :
    IsOpenMap (fun g : Fin b → Z ↦ fun i : Fin a ↦ g ⟨i.1, lt_of_lt_of_le i.2 hab⟩) := by
  let e : Fin a ⊕ Fin (b - a) ≃ Fin b :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le hab)).toEquiv
  let h : (Fin b → Z) ≃ₜ (Fin a → Z) × (Fin (b - a) → Z) :=
    (Homeomorph.piCongrLeft (Y := fun _ ↦ Z) e).symm.trans Homeomorph.sumArrowHomeomorphProdArrow
  rw [show (fun g : Fin b → Z ↦ fun i : Fin a ↦ g ⟨i.1, lt_of_lt_of_le i.2 hab⟩) = Prod.fst ∘ h
    by ext g i; rfl]
  exact isOpenMap_fst.comp h.isOpenMap

/-- Stage-tuple projections are open maps. -/
theorem isOpenMap_projStageTuple (k m r : ℕ) (hmr : m ≤ r) :
    IsOpenMap (projStageTuple k m r hmr) := by
  rw [show projStageTuple k m r hmr = Prod.map id (fun g i ↦ g ⟨i.1,
      Nat.lt_of_lt_of_le i.2 (Nat.sub_le_sub_right hmr k)⟩) by ext p <;> simp]
  exact IsOpenMap.id.prodMap (isOpenMap_finRestrict (Nat.sub_le_sub_right hmr k))

/-- Avoiding `TauCeti.eZero` in every pair coordinate of the stage tuple space is comeager. -/
lemma mem_residual_avoidEZero_stageTuple (k m : ℕ) :
    {p : (Fin k → ℕ → Bool) × (Fin (m - k) → (ℕ → Bool) × (ℕ → Bool)) |
      ∀ i : Fin (m - k), ¬ TauCeti.eZero (p.2 i).1 (p.2 i).2} ∈
      residual ((Fin k → ℕ → Bool) × (Fin (m - k) → (ℕ → Bool) × (ℕ → Bool))) := by
  rw [show {p : (Fin k → ℕ → Bool) × (Fin (m - k) → (ℕ → Bool) × (ℕ → Bool)) | ∀ i,
      ¬ TauCeti.eZero (p.2 i).1 (p.2 i).2} = ⋂ i : Fin (m - k),
      (fun p : (Fin k → ℕ → Bool) × (Fin (m - k) → (ℕ → Bool) × (ℕ → Bool)) ↦ p.2 i) ⁻¹'
        {q | ¬ TauCeti.eZero q.1 q.2} by ext p; simp]
  exact countable_iInter_mem.mpr fun i ↦ tendsto_residual_of_isOpenMap
    ((continuous_apply i).comp continuous_snd) ((isOpenMap_eval i).comp isOpenMap_snd)
    TauCeti.isMeagre_eZero

private def padSeq {n : ℕ} (u : Fin (n + 1) → ℕ → Bool) (m : ℕ) : ℕ → Bool :=
  if hm : m < n + 1 then u ⟨m, hm⟩ else fun _ ↦ false

private lemma padSeq_apply_lt {n m : ℕ} (u : Fin (n + 1) → ℕ → Bool) (hm : m < n + 1) :
    padSeq u m = u ⟨m, hm⟩ := dite_eq_left_of_eq_true (eq_true hm)

private lemma transpose_padSeq {n : ℕ} (u : Fin (n + 1) → ℕ → Bool) :
    (fun r i ↦ padSeq u i.1 r) = transposeCantor (Fin (n + 1)) u := by
  ext r i; simp [padSeq_apply_lt u i.2]

private lemma not_eZero_of_avoidEZero_zero {n : ℕ}
    {D0 : Set ((Fin 0 → ℕ → Bool) × (Fin (n + 1 - 0) → (ℕ → Bool) × (ℕ → Bool)))}
    (hD0 : ∀ p ∈ D0, ∀ i : Fin (n + 1 - 0), ¬ TauCeti.eZero (p.2 i).1 (p.2 i).2)
    {α : ∀ m : ℕ, (ℕ → Fin (m + 1) → Bool) → (ℕ → Bool)}
    {f : (ℕ → ℕ → Bool) → (ℕ → ℕ → Bool)}
    (hfα : ∀ (x : ℕ → ℕ → Bool) (m : ℕ), f x m = α m (fun r i ↦ x i.1 r))
    (hgen0 : ∀ (x y : ℕ → ℕ → Bool), ¬ TauCeti.eZero (x 0) (y 0) →
      evalStageTuple 0 (n + 1) (f x) (f y) ∈ D0)
    {u v : Fin (n + 1) → ℕ → Bool} (huv0 : ¬ TauCeti.eZero (u 0) (v 0)) :
    ¬ TauCeti.eZero (α n (transposeCantor (Fin (n + 1)) u))
      (α n (transposeCantor (Fin (n + 1)) v)) := by
  have hmem := hgen0 (padSeq u) (padSeq v) (by simpa [padSeq_apply_lt] using huv0)
  simpa [evalStageTuple_snd, hfα, transpose_padSeq] using hD0 _ hmem ⟨n, by omega⟩

private lemma eZeroFin_iff_of_avoidEZero_all {n : ℕ}
    {D : ∀ k : ℕ, k < n + 1 →
      Set ((Fin k → ℕ → Bool) × (Fin (n + 1 - k) → (ℕ → Bool) × (ℕ → Bool)))}
    (hD : ∀ (k : ℕ) (hk : k < n + 1), ∀ p ∈ D k hk,
      ¬ TauCeti.eZero (p.2 ⟨n - k, by omega⟩).1 (p.2 ⟨n - k, by omega⟩).2)
    {α : ∀ m : ℕ, (ℕ → Fin (m + 1) → Bool) → (ℕ → Bool)}
    {f : (ℕ → ℕ → Bool) → (ℕ → ℕ → Bool)}
    (hhom : (Descriptive.eZeroFin (n + 1)).IsBorelHom TauCeti.eZero
      (α n ∘ transposeCantor (Fin (n + 1))))
    (hfα : ∀ (x : ℕ → ℕ → Bool) (m : ℕ), f x m = α m (fun r i ↦ x i.1 r))
    (hgen : ∀ (x y : ℕ → ℕ → Bool) (k : ℕ) (hk : k < n + 1),
      (∀ i : Fin k, x i.1 = y i.1) → ¬ TauCeti.eZero (x k) (y k) →
      evalStageTuple k (n + 1) (f x) (f y) ∈ D k hk)
    (u v : Fin (n + 1) → ℕ → Bool) :
    Descriptive.eZeroFin (n + 1) u v ↔
      TauCeti.eZero (α n (transposeCantor (Fin (n + 1)) u))
        (α n (transposeCantor (Fin (n + 1)) v)) := by
  classical
  refine ⟨fun h ↦ hhom.map_rel h, fun hα ↦ ?_⟩
  by_contra hnot
  have hex : ∃ k : ℕ, ∃ hk : k < n + 1, ¬ TauCeti.eZero (u ⟨k, hk⟩) (v ⟨k, hk⟩) := by
    rw [Descriptive.eZeroFin_rel] at hnot; push Not at hnot
    obtain ⟨⟨k, hk⟩, hkv⟩ := hnot; exact ⟨k, hk, hkv⟩
  let k : ℕ := Nat.find hex
  obtain ⟨hk, hk_ne⟩ := Nat.find_spec hex
  have hk_lt : ∀ j : Fin k, TauCeti.eZero (u ⟨j.1, by omega⟩) (v ⟨j.1, by omega⟩) := fun j ↦ by
    by_contra hj; exact Nat.find_min hex j.2 ⟨by omega, hj⟩
  let u' : Fin (n + 1) → ℕ → Bool := fun j ↦ if j.1 < k then v j else u j
  have hu'u : Descriptive.eZeroFin (n + 1) u' u := fun j ↦ by
    dsimp [u']; split_ifs with hj
    exacts [TauCeti.eZero.symm (hk_lt ⟨j.1, hj⟩), TauCeti.eZero.refl _]
  have hxy_lt : ∀ i : Fin k, padSeq u' i.1 = padSeq v i.1 := fun i ↦ by
    simp [padSeq_apply_lt, show i.1 < n + 1 by omega, u', i.2]
  have hxk : padSeq u' k = u ⟨k, hk⟩ := by
    rw [padSeq_apply_lt _ hk]; exact ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl k))
  have hnot_eqv := hD k hk _ (hgen (padSeq u') (padSeq v) k hk hxy_lt
    (by rw [hxk, padSeq_apply_lt v hk]; exact hk_ne))
  simp only [evalStageTuple_snd, show k + (n - k) = n by omega, hfα, transpose_padSeq] at hnot_eqv
  exact hnot_eqv (TauCeti.eZero.trans (hhom.map_rel hu'u) hα)

/-! ### 3. Open-dense shrinking and finite-tree stage extension -/

private lemma dense_open_seq_of_mem_residual {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : s ∈ residual X) :
    ∃ U : ℕ → Set X, (∀ l, IsOpen (U l)) ∧ (∀ l, Dense (U l)) ∧ ⋂ l, U l ⊆ s := by
  obtain ⟨S, hSo, hSd, hSc, hSs⟩ := mem_residual_iff.mp hs
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨fun _ ↦ univ, fun _ ↦ isOpen_univ, fun _ ↦ dense_univ, by simpa using hSs⟩
  · obtain ⟨U, rfl⟩ := hSc.exists_eq_range hSne
    exact ⟨U, fun l ↦ hSo _ (mem_range_self l), fun l ↦ hSd _ (mem_range_self l),
      by simpa only [sInter_range] using hSs⟩

private lemma dense_iInter_of_isOpen {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {V : ι → Set X} (ho : ∀ i, IsOpen (V i)) (hd : ∀ i, Dense (V i)) :
    IsOpen (⋂ i, V i) ∧ Dense (⋂ i, V i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, IsOpen (⋂ i ∈ s, V i) ∧ Dense (⋂ i ∈ s, V i) by
    simpa using this Finset.univ
  intro s; induction s using Finset.induction with
  | empty => simp [isOpen_univ, dense_univ]
  | insert a s _ ih =>
    rw [show (⋂ i ∈ insert a s, V i) = V a ∩ ⋂ i ∈ s, V i by ext x; simp]
    exact ⟨(ho a).inter ih.1, (hd a).inter_of_isOpen_left ih.2 (ho a)⟩

private lemma exists_wordCylinder_subset_of_isOpen {V : Set (ℕ → Bool)} {z : ℕ → Bool}
    (hVo : IsOpen V) (hz : z ∈ V) :
    ∃ N : ℕ, ∀ M ≥ N, wordCylinder (List.ofFn fun j : Fin M ↦ z j) ⊆ V := by
  obtain ⟨I, W, hIW, hWV⟩ := isOpen_pi_iff.mp hVo z hz
  refine ⟨I.sup id + 1, fun M hM y hy ↦ hWV fun a ha ↦ ?_⟩
  have haM : a < M := lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) hM
  have hy_eq := (mem_wordCylinder_iff.mp hy) a (by simp [haM])
  rw [List.getElem_ofFn] at hy_eq; rw [hy_eq]; exact (hIW a ha).2

private lemma exists_wordCylinder_prod_subset {V : Set ((ℕ → Bool) × (ℕ → Bool))}
    {q : (ℕ → Bool) × (ℕ → Bool)} (hVo : IsOpen V) (hq : q ∈ V) :
    ∃ N : ℕ, ∀ M ≥ N, {y : (ℕ → Bool) × (ℕ → Bool) |
      y.1 ∈ wordCylinder (List.ofFn fun j : Fin M ↦ q.1 j) ∧
      y.2 ∈ wordCylinder (List.ofFn fun j : Fin M ↦ q.2 j)} ⊆ V := by
  obtain ⟨A, B, hAo, hBo, hpA, hpB, hAB⟩ := isOpen_prod_iff.mp hVo _ _ hq
  obtain ⟨Na, hNa⟩ := exists_wordCylinder_subset_of_isOpen hAo hpA
  obtain ⟨Nb, hNb⟩ := exists_wordCylinder_subset_of_isOpen hBo hpB
  exact ⟨max Na Nb, fun M hM _ ⟨h1, h2⟩ ↦
    hAB ⟨hNa M (le_trans (le_max_left _ _) hM) h1, hNb M (le_trans (le_max_right _ _) hM) h2⟩⟩

private lemma append_ofFn_eq_ofFn {z : ℕ → Bool} {w : List Bool} {N : ℕ}
    (hz : z ∈ wordCylinder w) (hw : w.length ≤ N) :
    w ++ List.ofFn (fun j : Fin (N - w.length) ↦ z (w.length + j.1)) =
      List.ofFn (fun j : Fin N ↦ z j) := by
  refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
  by_cases hil : i < w.length
  · rw [List.getElem_append_left hil, List.getElem_ofFn]
    exact (mem_wordCylinder_iff.mp hz i hil).symm
  · have hge : w.length ≤ i := Nat.le_of_not_lt hil
    rw [List.getElem_append_right hge, List.getElem_ofFn, List.getElem_ofFn]
    exact congrArg z (Nat.add_sub_cancel' hge)

private lemma list_prefix_append_right {α : Type*} (w u v : List α) (h : u <+: v) :
    w ++ u <+: w ++ v := by
  obtain ⟨s, rfl⟩ := h; rw [← List.append_assoc]; exact List.prefix_append _ _

private abbrev StageSpace (k m : ℕ) : Type :=
  (Fin k → ℕ → Bool) × (Fin (m - k) → (ℕ → Bool) × (ℕ → Bool))

private abbrev WordChoice (r : ℕ) : Type :=
  ∀ n : Fin (r + 1), (Fin (n.1 + 1) → Bool) → List Bool

private structure StageConstraint (r : ℕ) where
  k : Fin (r + 1)
  t : ∀ n : Fin (r + 1), Fin r → Fin (n.1 + 1) → Bool
  s : ∀ n : Fin (r + 1), Fin r → Fin (n.1 + 1) → Bool
  ξ : ∀ n : Fin (r + 1), Fin (n.1 + 1) → Bool
  ζ : ∀ n : Fin (r + 1), Fin (n.1 + 1) → Bool
  hne : ∀ n : Fin (r + 1), k.1 ≤ n.1 → ξ n ≠ ζ n

private lemma finite_stageConstraint (r : ℕ) : Finite (StageConstraint r) := by
  let emb : StageConstraint r → Fin (r + 1) × (∀ n : Fin (r + 1), Fin r → Fin (n.1 + 1) → Bool) ×
      (∀ n : Fin (r + 1), Fin r → Fin (n.1 + 1) → Bool) ×
      (∀ n : Fin (r + 1), Fin (n.1 + 1) → Bool) × (∀ n : Fin (r + 1), Fin (n.1 + 1) → Bool) :=
    fun c ↦ (c.k, c.t, c.s, c.ξ, c.ζ)
  refine Finite.of_injective emb fun c₁ c₂ h ↦ ?_
  cases c₁; cases c₂; simp only [emb, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

private def boxW1 {r : ℕ} (prev : ∀ n : Fin (r + 1), (Fin r → Fin (n.1 + 1) → Bool) → List Bool)
    (cur : WordChoice r) (c : StageConstraint r) (n : Fin (r + 1)) : List Bool :=
  prev n (c.t n) ++ cur n (c.ξ n)

private def boxW2 {r : ℕ} (prev : ∀ n : Fin (r + 1), (Fin r → Fin (n.1 + 1) → Bool) → List Bool)
    (cur : WordChoice r) (c : StageConstraint r) (n : Fin (r + 1)) : List Bool :=
  prev n (c.s n) ++ cur n (c.ζ n)

private def constraintBox {r : ℕ}
    (prev : ∀ n : Fin (r + 1), (Fin r → Fin (n.1 + 1) → Bool) → List Bool)
    (cur : WordChoice r) (c : StageConstraint r) : Set (StageSpace c.k.1 (r + 1)) :=
  { p | (∀ i : Fin c.k.1, p.1 i ∈ wordCylinder (boxW1 prev cur c ⟨i.1, Nat.lt_trans i.2 c.k.2⟩)) ∧
        (∀ i : Fin (r + 1 - c.k.1),
          (p.2 i).1 ∈ wordCylinder (boxW1 prev cur c ⟨c.k.1 + i.1, by omega⟩) ∧
          (p.2 i).2 ∈ wordCylinder (boxW2 prev cur c ⟨c.k.1 + i.1, by omega⟩)) }

private lemma isOpen_constraintBox {r : ℕ}
    (prev : ∀ n : Fin (r + 1), (Fin r → Fin (n.1 + 1) → Bool) → List Bool)
    (cur : WordChoice r) (c : StageConstraint r) : IsOpen (constraintBox prev cur c) := by
  rw [show constraintBox prev cur c = (⋂ i : Fin c.k.1,
        (fun p : StageSpace c.k.1 (r + 1) ↦ p.1 i) ⁻¹'
          wordCylinder (boxW1 prev cur c ⟨i.1, Nat.lt_trans i.2 c.k.2⟩)) ∩
      ((⋂ i : Fin (r + 1 - c.k.1), (fun p : StageSpace c.k.1 (r + 1) ↦ (p.2 i).1) ⁻¹'
        wordCylinder (boxW1 prev cur c ⟨c.k.1 + i.1, by omega⟩)) ∩
       (⋂ i : Fin (r + 1 - c.k.1), (fun p : StageSpace c.k.1 (r + 1) ↦ (p.2 i).2) ⁻¹'
        wordCylinder (boxW2 prev cur c ⟨c.k.1 + i.1, by omega⟩))) by
    ext p; simp [constraintBox, forall_and]]
  exact (isOpen_iInter_of_finite fun i ↦ (isOpen_wordCylinder _).preimage
      ((continuous_apply i).comp continuous_fst)).inter <|
    (isOpen_iInter_of_finite fun i ↦ (isOpen_wordCylinder _).preimage
        (continuous_fst.comp ((continuous_apply i).comp continuous_snd))).inter <|
      isOpen_iInter_of_finite fun i ↦ (isOpen_wordCylinder _).preimage
        (continuous_snd.comp ((continuous_apply i).comp continuous_snd))

private lemma nonempty_constraintBox {r : ℕ}
    (prev : ∀ n : Fin (r + 1), (Fin r → Fin (n.1 + 1) → Bool) → List Bool)
    (cur : WordChoice r) (c : StageConstraint r) : (constraintBox prev cur c).Nonempty :=
  ⟨(fun i ↦ prependWord (boxW1 prev cur c ⟨i.1, Nat.lt_trans i.2 c.k.2⟩) (fun _ ↦ false),
    fun i ↦ (prependWord (boxW1 prev cur c ⟨c.k.1 + i.1, by omega⟩) (fun _ ↦ false),
      prependWord (boxW2 prev cur c ⟨c.k.1 + i.1, by omega⟩) (fun _ ↦ false))),
   fun _ ↦ prependWord_mem_wordCylinder _ _,
   fun _ ↦ ⟨prependWord_mem_wordCylinder _ _, prependWord_mem_wordCylinder _ _⟩⟩

private lemma constraintBox_mono {r : ℕ}
    (prev : ∀ n : Fin (r + 1), (Fin r → Fin (n.1 + 1) → Bool) → List Bool)
    {cur cur' : WordChoice r} (hpref : ∀ n η, cur n η <+: cur' n η) (c : StageConstraint r) :
    constraintBox prev cur' c ⊆ constraintBox prev cur c := fun _ ⟨hp1, hp2⟩ ↦
  ⟨fun i ↦ (list_prefix_append_right _ _ _ (hpref _ _)).wordCylinder_subset (hp1 i),
   fun i ↦ ⟨(list_prefix_append_right _ _ _ (hpref _ _)).wordCylinder_subset (hp2 i).1,
     (list_prefix_append_right _ _ _ (hpref _ _)).wordCylinder_subset (hp2 i).2⟩⟩

private lemma exists_wordChoice_extend_one {r : ℕ}
    (prev : ∀ n : Fin (r + 1), (Fin r → Fin (n.1 + 1) → Bool) → List Bool)
    {c : StageConstraint r} {Dtarget : Set (StageSpace c.k.1 (r + 1))}
    (hDo : IsOpen Dtarget) (hDd : Dense Dtarget) (cur : WordChoice r) :
    ∃ cur' : WordChoice r,
      (∀ n η, cur n η <+: cur' n η) ∧ constraintBox prev cur' c ⊆ Dtarget := by
  classical
  obtain ⟨p, hpBox, hpD⟩ := hDd.inter_open_nonempty (constraintBox prev cur c)
    (isOpen_constraintBox prev cur c) (nonempty_constraintBox prev cur c)
  obtain ⟨U1, U2, hU1o, hU2o, hp1U, hp2U, hUsub⟩ := isOpen_prod_iff.mp hDo p.1 p.2 hpD
  obtain ⟨I1, V1, hV1, hV1sub⟩ := isOpen_pi_iff.mp hU1o p.1 hp1U
  obtain ⟨I2, V2, hV2, hV2sub⟩ := isOpen_pi_iff.mp hU2o p.2 hp2U
  choose! N1 hN1 using fun i (hi : i ∈ I1) ↦
    exists_wordCylinder_subset_of_isOpen (hV1 i hi).1 (hV1 i hi).2
  choose! N2 hN2 using fun i (hi : i ∈ I2) ↦
    exists_wordCylinder_prod_subset (hV2 i hi).1 (hV2 i hi).2
  let ext (z : ℕ → Bool) (w : List Bool) (M : ℕ) : List Bool :=
    List.ofFn fun j : Fin (M - w.length) ↦ z (w.length + j.1)
  let Mlen : ℕ := max (max (I1.sup N1) (I2.sup N2))
    (Finset.univ.sup fun n ↦ max (boxW1 prev cur c n).length (boxW2 prev cur c n).length)
  let suf (n : Fin (r + 1)) (η : Fin (n.1 + 1) → Bool) : List Bool :=
    if hlt : n.1 < c.k.1 then
      if η = c.ξ n then ext (p.1 ⟨n.1, hlt⟩) (boxW1 prev cur c n) Mlen else []
    else if η = c.ξ n then ext (p.2 ⟨n.1 - c.k.1, by omega⟩).1 (boxW1 prev cur c n) Mlen
    else if η = c.ζ n then ext (p.2 ⟨n.1 - c.k.1, by omega⟩).2 (boxW2 prev cur c n) Mlen
    else []
  let cur' : WordChoice r := fun n η ↦ cur n η ++ suf n η
  have hlen_le : ∀ n : Fin (r + 1),
      max (boxW1 prev cur c n).length (boxW2 prev cur c n).length ≤ Mlen := fun n ↦
    (Finset.le_sup (f := fun m ↦ max (boxW1 prev cur c m).length (boxW2 prev cur c m).length)
      (Finset.mem_univ n)).trans (le_max_right _ _)
  refine ⟨cur', fun _ _ ↦ List.prefix_append _ _,
    fun q ⟨hq1, hq2⟩ ↦ hUsub ⟨hV1sub fun i hi ↦ ?_, hV2sub fun i hi ↦ ?_⟩⟩
  · have hcur : boxW1 prev cur' c ⟨i.1, Nat.lt_trans i.2 c.k.2⟩ =
        boxW1 prev cur c ⟨i.1, Nat.lt_trans i.2 c.k.2⟩ ++
          ext (p.1 i) (boxW1 prev cur c ⟨i.1, Nat.lt_trans i.2 c.k.2⟩) Mlen := by
      simp only [boxW1, cur', suf, dite_eq_left_of_eq_true (eq_true i.2), ↓reduceIte,
        List.append_assoc]
    have hq_mem := hq1 i
    rw [hcur, append_ofFn_eq_ofFn (hpBox.1 i) ((le_max_left _ _).trans (hlen_le _))] at hq_mem
    exact hN1 i hi Mlen ((Finset.le_sup hi).trans ((le_max_left _ _).trans (le_max_left _ _)))
      hq_mem
  · have hidx : (⟨(c.k.1 + i.1) - c.k.1, by omega⟩ : Fin (r + 1 - c.k.1)) = i :=
      Fin.ext (Nat.add_sub_cancel_left c.k.1 i.1)
    have hcur1 : boxW1 prev cur' c ⟨c.k.1 + i.1, by omega⟩ =
        boxW1 prev cur c ⟨c.k.1 + i.1, by omega⟩ ++
          ext (p.2 i).1 (boxW1 prev cur c ⟨c.k.1 + i.1, by omega⟩) Mlen := by
      simp only [boxW1, cur', suf, dite_eq_right_of_eq_false
        (eq_false (by omega : ¬ c.k.1 + i.1 < c.k.1)), ↓reduceIte, hidx, List.append_assoc]
    have hcur2 : boxW2 prev cur' c ⟨c.k.1 + i.1, by omega⟩ =
        boxW2 prev cur c ⟨c.k.1 + i.1, by omega⟩ ++
          ext (p.2 i).2 (boxW2 prev cur c ⟨c.k.1 + i.1, by omega⟩) Mlen := by
      have hne := (c.hne ⟨c.k.1 + i.1, by omega⟩ (Nat.le_add_right c.k.1 i.1)).symm
      simp only [boxW2, cur', suf, dite_eq_right_of_eq_false
        (eq_false (by omega : ¬ c.k.1 + i.1 < c.k.1)),
        ite_eq_right_of_eq_false _ _ (eq_false hne), ↓reduceIte, hidx, List.append_assoc]
    have hq_mem := hq2 i
    rw [hcur1, append_ofFn_eq_ofFn (hpBox.2 i).1 ((le_max_left _ _).trans (hlen_le _))] at hq_mem
    rw [hcur2, append_ofFn_eq_ofFn (hpBox.2 i).2 ((le_max_right _ _).trans (hlen_le _))] at hq_mem
    exact hN2 i hi Mlen ((Finset.le_sup hi).trans ((le_max_right _ _).trans (le_max_left _ _)))
      hq_mem

private lemma exists_wordChoice_extend_list {r : ℕ}
    (prev : ∀ n : Fin (r + 1), (Fin r → Fin (n.1 + 1) → Bool) → List Bool)
    (Dtarget : ∀ k : Fin (r + 1), Set (StageSpace k.1 (r + 1)))
    (hD : ∀ k : Fin (r + 1), IsOpen (Dtarget k) ∧ Dense (Dtarget k))
    (cs : List (StageConstraint r)) (cur₀ : WordChoice r) :
    ∃ cur : WordChoice r, (∀ n η, cur₀ n η <+: cur n η) ∧
      (∀ c ∈ cs, constraintBox prev cur c ⊆ Dtarget c.k) := by
  induction cs generalizing cur₀ with
  | nil => exact ⟨cur₀, fun _ _ ↦ List.prefix_refl _, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons c cs ih =>
    obtain ⟨cur₁, hpref₁, hbox₁⟩ := exists_wordChoice_extend_one prev (hD c.k).1 (hD c.k).2 cur₀
    obtain ⟨cur, hpref₂, hbox₂⟩ := ih cur₁
    refine ⟨cur, fun n η ↦ (hpref₁ n η).trans (hpref₂ n η), fun c' hc' ↦ ?_⟩
    rcases List.mem_cons.mp hc' with rfl | hc'_cs
    · exact (constraintBox_mono prev hpref₂ c').trans hbox₁
    · exact hbox₂ c' hc'_cs

private lemma exists_stageStep (r : ℕ)
    (prev : ∀ n : ℕ, (Fin r → Fin (n + 1) → Bool) → List Bool)
    (Dtarget : ∀ k : Fin (r + 1), Set (StageSpace k.1 (r + 1)))
    (hD : ∀ k : Fin (r + 1), IsOpen (Dtarget k) ∧ Dense (Dtarget k)) :
    ∃ (a : ∀ n : ℕ, (Fin (n + 1) → Bool) → List Bool) (Lstep : ℕ → ℕ),
      (∀ n η, (a n η).length = Lstep n) ∧ (∀ n, n < r + 1 → 1 ≤ Lstep n) ∧
      (∀ c : StageConstraint r,
        constraintBox (fun n ↦ prev n.1) (fun n ↦ a n.1) c ⊆ Dtarget c.k) := by
  classical
  have : Finite (StageConstraint r) := finite_stageConstraint r
  let cs := (Set.finite_univ : (Set.univ : Set (StageConstraint r)).Finite).toFinset.toList
  obtain ⟨cur, _, hbox⟩ := exists_wordChoice_extend_list (fun n ↦ prev n.1) Dtarget hD cs
    (fun _ _ ↦ [])
  let M : Fin (r + 1) → ℕ := fun n ↦
    max 1 (Finset.univ.sup fun η : Fin (n.1 + 1) → Bool ↦ (cur n η).length)
  let a : ∀ n : ℕ, (Fin (n + 1) → Bool) → List Bool := fun n η ↦
    if hn : n < r + 1 then
      cur ⟨n, hn⟩ η ++ List.replicate (M ⟨n, hn⟩ - (cur ⟨n, hn⟩ η).length) false
    else []
  let Lstep : ℕ → ℕ := fun n ↦ if hn : n < r + 1 then M ⟨n, hn⟩ else 0
  refine ⟨a, Lstep, fun n η ↦ ?_, fun n hn ↦ ?_, fun c ↦ ?_⟩
  · dsimp [a, Lstep]; split_ifs with hn
    · simp only [List.length_append, List.length_replicate]
      exact Nat.add_sub_of_le ((Finset.le_sup (f := fun η' ↦ (cur ⟨n, hn⟩ η').length)
        (Finset.mem_univ η)).trans (le_max_right _ _))
    · simp
  · dsimp [Lstep]; rw [dite_eq_left_of_eq_true (eq_true hn)]; exact le_max_left _ _
  · have hpref : ∀ n : Fin (r + 1), ∀ η, cur n η <+: a n.1 η := fun n η ↦ by
      dsimp [a]; rw [ite_eq_left_of_eq_true _ _ (eq_true n.2)]; exact List.prefix_append _ _
    exact (constraintBox_mono (fun n ↦ prev n.1) hpref c).trans (hbox c (by simp [cs]))

/-! ### 4. Main stagewise construction theorem -/

/-- Main stagewise tree construction: given any countable family of comeager target sets
`D k m hkm` (`k < m`), there exist continuous Borel homomorphisms
`α n : (ℕ → Fin (n + 1) → Bool) → (ℕ → Bool)` (reducing `Descriptive.eZeroFin (n + 1)` to
`TauCeti.eZero` via `transposeCantor`) and `f : (ℕ → ℕ → Bool) → (ℕ → ℕ → Bool)` with
`f x n = α n (fun r i ↦ x i.1 r)` satisfying the stagewise splitting genericity property. -/
theorem exists_borelHom_eZeroNat_of_mem_residual_stageTuple
    (D : ∀ k m : ℕ, k < m →
      Set ((Fin k → ℕ → Bool) × (Fin (m - k) → (ℕ → Bool) × (ℕ → Bool))))
    (hD : ∀ (k m : ℕ) (hkm : k < m), D k m hkm ∈
      residual ((Fin k → ℕ → Bool) × (Fin (m - k) → (ℕ → Bool) × (ℕ → Bool)))) :
    ∃ (α : ∀ n : ℕ, (ℕ → Fin (n + 1) → Bool) → (ℕ → Bool))
      (f : (ℕ → ℕ → Bool) → (ℕ → ℕ → Bool)),
      (∀ n : ℕ, Continuous (α n)) ∧
      (∀ n : ℕ,
        (Filter.germSetoid Filter.atTop (Fin (n + 1) → Bool)).IsBorelHom TauCeti.eZero (α n)) ∧
      (∀ n : ℕ,
        (Descriptive.eZeroFin (n + 1)).IsBorelHom TauCeti.eZero
          (α n ∘ transposeCantor (Fin (n + 1)))) ∧
      (∀ n : ℕ, ∀ u v : Fin (n + 1) → ℕ → Bool,
        Descriptive.eZeroFin (n + 1) u v ↔
          TauCeti.eZero (α n (transposeCantor (Fin (n + 1)) u))
            (α n (transposeCantor (Fin (n + 1)) v))) ∧
      Continuous f ∧
      Descriptive.eZeroNat.IsBorelHom Descriptive.eZeroNat f ∧
      (∀ (x : ℕ → ℕ → Bool) (n : ℕ), f x n = α n (fun r i ↦ x i.1 r)) ∧
      (∀ (x y : ℕ → ℕ → Bool) (k m : ℕ) (hkm : k < m),
        (∀ i : Fin k, x i.1 = y i.1) → ¬ TauCeti.eZero (x k) (y k) →
        evalStageTuple k m (f x) (f y) ∈ D k m hkm) := by
  classical
  let D' : ∀ k m : ℕ, k < m → Set (StageSpace k m) := fun k m hkm ↦
    D k m hkm ∩ {p | ∀ i : Fin (m - k), ¬ TauCeti.eZero (p.2 i).1 (p.2 i).2}
  choose U hUo hUd hUsub using fun k m hkm ↦ dense_open_seq_of_mem_residual
    (inter_mem (hD k m hkm) (mem_residual_avoidEZero_stageTuple k m))
  let Dstep : ∀ k r : ℕ, k < r → Set (StageSpace k r) := fun k r _ ↦
    ⋂ p : {m : Fin (r + 1) // k < m.1} × Fin (r + 1),
      projStageTuple k p.1.1.1 r (Nat.lt_succ_iff.mp p.1.1.2) ⁻¹' U k p.1.1.1 p.1.2 p.2.1
  have hDstep : ∀ (k r : ℕ) (hkr : k < r), IsOpen (Dstep k r hkr) ∧ Dense (Dstep k r hkr) :=
    fun k r _ ↦ dense_iInter_of_isOpen
      (fun p ↦ (hUo _ _ _ _).preimage (continuous_projStageTuple _ _ _ _))
      (fun p ↦ (hUd _ _ _ _).preimage (isOpenMap_projStageTuple _ _ _ _))
  choose stepChoice stepL hstep_spec using fun r prev ↦
    exists_stageStep r prev (fun k ↦ Dstep k.1 (r + 1) k.2) (fun k ↦ hDstep k.1 (r + 1) k.2)
  let state : ∀ r : ℕ, (∀ n : ℕ, (Fin r → Fin (n + 1) → Bool) → List Bool) × (ℕ → ℕ) :=
    Nat.rec (fun _ _ ↦ [], fun _ ↦ 0) fun r ih ↦
      (fun n t ↦ ih.1 n (Fin.init t) ++ stepChoice r ih.1 n (t (Fin.last r)),
       fun n ↦ ih.2 n + stepL r ih.1 n)
  let tree : ∀ r n : ℕ, (Fin r → Fin (n + 1) → Bool) → List Bool := fun r ↦ (state r).1
  let Ltree : ℕ → ℕ → ℕ := fun r ↦ (state r).2
  have htree_len : ∀ r n t, (tree r n t).length = Ltree r n := by
    intro r; induction r with
    | zero => simp [tree, Ltree, state]
    | succ r ih => intro n t; simp [tree, Ltree, state, ih, (hstep_spec r (tree r)).1]
  have hL_mono : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → ∀ n, Ltree r₁ n ≤ Ltree r₂ n := by
    intro r₁ r₂ h n; induction r₂, h using Nat.le_induction with
    | base => rfl | succ _ _ ih => exact ih.trans (Nat.le_add_right _ _)
  have htree_len_ge : ∀ r n, n < r → r - n ≤ Ltree r n := by
    intro r; induction r with
    | zero => exact fun _ hn ↦ by omega
    | succ r ih =>
      intro n hn; have := (hstep_spec r (tree r)).2.1 n hn
      have : n < r → r - n ≤ Ltree r n := ih n
      change r + 1 - n ≤ Ltree r n + stepL r (tree r) n; omega
  have htree_pref_le : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → ∀ n (u : ℕ → Fin (n + 1) → Bool),
      tree r₁ n (fun i ↦ u i.1) <+: tree r₂ n (fun i ↦ u i.1) := by
    intro r₁ r₂ hr n u; induction r₂, hr using Nat.le_induction with
    | base => exact List.prefix_refl _ | succ _ _ ih => exact ih.trans (List.prefix_append _ _)
  have hα_lt : ∀ n j (t : Fin (n + j + 1) → Fin (n + 1) → Bool),
      j < (tree (n + j + 1) n t).length := fun n j t ↦ by
    rw [htree_len]; exact Nat.lt_of_lt_of_le (by omega) (htree_len_ge (n + j + 1) n (by omega))
  let α : ∀ n : ℕ, (ℕ → Fin (n + 1) → Bool) → (ℕ → Bool) := fun n u j ↦
    (tree (n + j + 1) n (fun i ↦ u i.1))[j]'(hα_lt n j _)
  have hα_cyl : ∀ {r n : ℕ}, n < r → ∀ u : ℕ → Fin (n + 1) → Bool,
      α n u ∈ wordCylinder (tree r n (fun i ↦ u i.1)) := fun {r n} _ u ↦ by
    rw [mem_wordCylinder_iff]; intro j hj
    rcases le_or_gt (n + j + 1) r with hle | hgt
    · exact (htree_pref_le hle n u).getElem (i := j) (hα_lt n j _)
    · exact ((htree_pref_le (le_of_lt hgt) n u).getElem (i := j) hj).symm
  have hα_cont : ∀ n : ℕ, Continuous (α n) := fun n ↦
    continuous_pi fun j ↦ (continuous_of_discreteTopology (f := fun t ↦
      (tree (n + j + 1) n t)[j]'(hα_lt n j t))).comp (continuous_pi fun i ↦ continuous_apply i.1)
  have hα_hom_germ : ∀ n : ℕ,
      (Filter.germSetoid Filter.atTop (Fin (n + 1) → Bool)).IsBorelHom TauCeti.eZero (α n) :=
    fun n ↦ by
      refine ⟨(hα_cont n).measurable, fun u v huv ↦ ?_⟩
      obtain ⟨M, hM⟩ := eventually_atTop.mp huv
      let R : ℕ := max M (n + 1)
      have hagree : ∀ s : ℕ, R ≤ s → ∀ j : ℕ, Ltree R n ≤ j → (hjLt : j < Ltree s n) →
          (tree s n (fun i ↦ u i.1))[j]'(by rw [htree_len]; exact hjLt) =
          (tree s n (fun i ↦ v i.1))[j]'(by rw [htree_len]; exact hjLt) := by
        intro s hs; induction s, hs using Nat.le_induction with
        | base => intro _ _ _; omega
        | succ s hs ih =>
          intro j hjL hjLt; by_cases hj : j < Ltree s n
          · exact ((htree_pref_le (Nat.le_succ s) n u).getElem
              (by rw [htree_len]; exact hj)).symm.trans ((ih j hjL hj).trans
                ((htree_pref_le (Nat.le_succ s) n v).getElem (by rw [htree_len]; exact hj)))
          · have hstep_at (w : ℕ → Fin (n + 1) → Bool) :
                (tree (s + 1) n (fun i ↦ w i.1))[j]'(by rw [htree_len]; exact hjLt) =
                (stepChoice s (tree s) n (w s))[j - Ltree s n]'(by
                  rw [(hstep_spec s (tree s)).1]
                  change j < Ltree s n + stepL s (tree s) n at hjLt; omega) := by
              have hlen : (tree s n (fun i ↦ w i.1)).length = Ltree s n := htree_len s n _
              have hidx : (tree s n (fun i ↦ w i.1)).length ≤ j := by omega
              simp only [show tree (s + 1) n (fun i ↦ w i.1) = tree s n (fun i ↦ w i.1) ++
                stepChoice s (tree s) n (w s) from rfl, List.getElem_append_right hidx, hlen]
            rw [hstep_at u, hstep_at v, hM s (le_trans (le_max_left _ _) hs)]
      refine TauCeti.eZero_iff.mpr (eventually_atTop.mpr ⟨Ltree R n, fun j hj ↦ ?_⟩)
      let s : ℕ := max R (n + j + 1)
      have hj_lt : j < Ltree (n + j + 1) n :=
        Nat.lt_of_lt_of_le (by omega) (htree_len_ge (n + j + 1) n (by omega))
      have hL_lt : j < Ltree s n := lt_of_lt_of_le hj_lt (hL_mono (le_max_right _ _) n)
      exact ((htree_pref_le (le_max_right _ _) n u).getElem
        (by rw [htree_len]; exact hj_lt)).trans ((hagree s (le_max_left _ _) j hj hL_lt).trans
          ((htree_pref_le (le_max_right _ _) n v).getElem (by rw [htree_len]; exact hj_lt)).symm)
  have hα_hom_fin : ∀ n : ℕ, (Descriptive.eZeroFin (n + 1)).IsBorelHom TauCeti.eZero
      (α n ∘ transposeCantor (Fin (n + 1))) :=
    fun n ↦ isBorelHom_germSetoid_iff_eZeroFin.mp (hα_hom_germ n)
  let f : (ℕ → ℕ → Bool) → (ℕ → ℕ → Bool) := fun x n ↦ α n (fun r i ↦ x i.1 r)
  have hf_cont : Continuous f := continuous_pi fun n ↦ (hα_cont n).comp
    ((transposeCantor (Fin (n + 1))).continuous.comp (Descriptive.continuous_eZeroProj (n + 1)))
  have hf_hom : Descriptive.eZeroNat.IsBorelHom Descriptive.eZeroNat f :=
    ⟨hf_cont.measurable, fun _ _ hxy n ↦
      (hα_hom_fin n).map_rel ((Descriptive.isBorelHom_eZeroProj (n + 1)).map_rel hxy)⟩
  have hgen' : ∀ (x y : ℕ → ℕ → Bool) (k m : ℕ) (hkm : k < m),
      (∀ i : Fin k, x i.1 = y i.1) → ¬ TauCeti.eZero (x k) (y k) →
      evalStageTuple k m (f x) (f y) ∈ D' k m hkm := by
    intro x y k m hkm _ hne
    refine hUsub k m hkm (mem_iInter.mpr fun l ↦ ?_)
    obtain ⟨r, hr_ne, hr_gt⟩ := (by rwa [Set.Infinite, ← TauCeti.eZero_iff_finite] :
      {r : ℕ | x k r ≠ y k r}.Infinite).exists_gt (max m l)
    let c : StageConstraint r :=
      { k := ⟨k, by omega⟩, t := fun _ j i ↦ x i.1 j.1, s := fun _ j i ↦ y i.1 j.1
        ξ := fun _ i ↦ x i.1 r, ζ := fun _ i ↦ y i.1 r
        hne := fun n hn hEq ↦ hr_ne (congrFun hEq ⟨k, by dsimp at hn; omega⟩) }
    have hck : c.k.1 = k := rfl
    have hbox_mem : evalStageTuple k (r + 1) (f x) (f y) ∈
        constraintBox (fun n ↦ tree r n.1) (fun n ↦ stepChoice r (tree r) n.1) c :=
      ⟨fun i ↦ hα_cyl (r := r + 1) (n := i.1) (by rw [hck] at i; omega) (fun q j ↦ x j.1 q),
       fun i ↦ ⟨hα_cyl (r := r + 1) (n := k + i.1) (by rw [hck] at i; omega) (fun q j ↦ x j.1 q),
         hα_cyl (r := r + 1) (n := k + i.1) (by rw [hck] at i; omega) (fun q j ↦ y j.1 q)⟩⟩
    have hproj : projStageTuple k m (r + 1) (by omega)
        (evalStageTuple k (r + 1) (f x) (f y)) ∈ U k m hkm l := mem_iInter.mp
      ((hstep_spec r (tree r)).2.2 c hbox_mem) ⟨⟨⟨m, by omega⟩, hkm⟩, ⟨l, by omega⟩⟩
    rwa [projStageTuple_evalStageTuple] at hproj
  have hα_red : ∀ n : ℕ, ∀ u v : Fin (n + 1) → ℕ → Bool,
      Descriptive.eZeroFin (n + 1) u v ↔
        TauCeti.eZero (α n (transposeCantor (Fin (n + 1)) u))
          (α n (transposeCantor (Fin (n + 1)) v)) := fun n u v ↦
    eZeroFin_iff_of_avoidEZero_all (D := fun k hk ↦ D' k (n + 1) hk)
      (fun k hk p hp ↦ hp.2 ⟨n - k, by omega⟩) (hα_hom_fin n) (fun _ _ ↦ rfl)
      (fun x y k hk hlt hne ↦ hgen' x y k (n + 1) hk hlt hne) u v
  exact ⟨α, f, hα_cont, hα_hom_germ, hα_hom_fin, hα_red, hf_cont, hf_hom,
    fun _ _ ↦ rfl, fun x y k m hkm hlt hne ↦ (hgen' x y k m hkm hlt hne).1⟩

end Papers.arxiv_2408_01261
