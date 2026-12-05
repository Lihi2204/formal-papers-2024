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
public import PaperLib.SetTheory.Descriptive.SuslinBaire

import Papers.arxiv_2408_01261.Symmetries
import Papers.arxiv_2408_01261.StageConstruction
import TauCeti.SetTheory.Descriptive.GenericErgodicity
import TauCeti.Topology.Baire.BaireMeasurableMap
import TauCeti.Topology.Baire.KuratowskiUlam

/-!
# Reformulated Generic Dichotomy for $E_0^{\mathbb{N}}$

This module formalizes Section 3.2 and the concluding deduction in Section 3.3 of Assaf Shani's
*Generic dichotomy for homomorphisms for $E_0^{\mathbb{N}}$* (`arXiv:2408.01261v1`) in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Coordinate splitting and triple configurations**: `splitAt`, `splitAtHomeomorph`,
   `TripleIndex k`, `tripleToPair`, and the descending chain of pullback equivalence relations
   $E_0^k$ on `ℕ → ℕ → Bool`.
2. **Lemma 3.3 (`exists_mem_residual_triple_not_rel`)**: if an analytic equivalence relation `E`
   extending `Descriptive.eZeroNat` fails to extend `Descriptive.eZeroFin k` on any comeager set,
   then `¬ E (tripleToPair k p).1 (tripleToPair k p).2` holds on a comeager set
   `C_k ⊆ TripleIndex k → ℕ → Bool`.
3. **Target sets `D_km` and Claim 3.6 (`not_rel_of_prefix_eq_not_eZero`)**: shrinking each `C_k`
   to a comeager $G_\delta$ set `C'_k ⊆ C_k` (`TauCeti.exists_isGδ_subset_mem_residual`),
   defining the comeager stage targets `D_km k m (C'_k k) ⊆ StageSpace k m` via Kuratowski–Ulam,
   and proving via `Symmetries` and `StageConstruction` that any stagewise-generic homomorphism
   separates pairs agreeing below `k` and differing outside `TauCeti.eZero` at `k`.
4. **Theorem 3.2 (`main_dichotomy_reformulated`)**: every analytic equivalence relation `E` on
   `ℕ → ℕ → Bool` extending `Descriptive.eZeroNat` either Borel-reduces `Descriptive.eZeroNat`
   or extends `Descriptive.eZeroFin k` (pulled back via `Descriptive.eZeroProj k`) on a comeager
   set for some `k : ℕ`.
-/

public section

namespace Papers.arxiv_2408_01261

open Filter Function Set Topology

/-! ### 1. Coordinate splitting, `splitAtHomeomorph`, and `TripleIndex` -/

section CoordinateSplit

variable {α : Type*}

/-- Splice a finite prefix `a : Fin k → α` and an infinite tail `b : ℕ → α` at coordinate `k`
into a sequence `ℕ → α`. -/
def splitAt (k : ℕ) (a : Fin k → α) (b : ℕ → α) : ℕ → α :=
  fun n ↦ if hn : n < k then a ⟨n, hn⟩ else b (n - k)

/-- Definitional equation for `splitAt`. -/
lemma splitAt_def (k : ℕ) (a : Fin k → α) (b : ℕ → α) :
    splitAt k a b = fun n ↦ if hn : n < k then a ⟨n, hn⟩ else b (n - k) := by rfl

/-- Evaluating `splitAt k a b` at `n < k` returns `a ⟨n, hn⟩`. -/
@[simp, grind =]
lemma splitAt_lt {k n : ℕ} (a : Fin k → α) (b : ℕ → α) (hn : n < k) :
    splitAt k a b n = a ⟨n, hn⟩ :=
  dite_eq_left hn

/-- Evaluating `splitAt k a b` at `k + n` returns `b n`. -/
@[simp, grind =]
lemma splitAt_add (k n : ℕ) (a : Fin k → α) (b : ℕ → α) :
    splitAt k a b (k + n) = b n := by
  dsimp [splitAt]
  rw [dite_eq_right (by omega)]
  exact congrArg b (by omega)

/-- Evaluating `splitAt k a b` at `n` with `¬ n < k` returns `b (n - k)`. -/
lemma splitAt_of_not_lt {k n : ℕ} (a : Fin k → α) (b : ℕ → α) (hn : ¬ n < k) :
    splitAt k a b n = b (n - k) :=
  dite_eq_right hn

/-- Projecting `splitAt k a b` to the first `k` coordinates recovers `a`. -/
@[simp, grind =]
lemma eZeroProj_splitAt (k : ℕ) (a : Fin k → ℕ → Bool) (b : ℕ → ℕ → Bool) :
    Descriptive.eZeroProj k (splitAt k a b) = a := by
  ext i n
  exact congrFun (splitAt_lt a b i.2) n

/-- Splicing the prefix and shifted tail of `x : ℕ → α` recovers `x`. -/
lemma splitAt_prefix_tail (k : ℕ) (x : ℕ → α) :
    splitAt k (fun i : Fin k ↦ x i.1) (fun n ↦ x (k + n)) = x := by
  ext n
  by_cases hn : n < k
  · exact splitAt_lt _ _ hn
  · rw [splitAt_of_not_lt _ _ hn]
    exact congrArg x (Nat.add_sub_of_le (Nat.le_of_not_lt hn))

/-- Pointwise scalar multiplication distributes over `splitAt`. -/
@[simp]
lemma splitAt_smul {M : Type*} [SMul M α] (k : ℕ)
    (g₁ : Fin k → M) (g₂ : ℕ → M) (a : Fin k → α) (b : ℕ → α) :
    splitAt k g₁ g₂ • splitAt k a b = splitAt k (g₁ • a) (g₂ • b) := by
  ext n
  change splitAt k g₁ g₂ n • splitAt k a b n = splitAt k (g₁ • a) (g₂ • b) n
  by_cases hn : n < k
  · simp [hn]
  · simp [splitAt_of_not_lt _ _ hn]

/-- Continuity of `splitAt k` as a map from `(Fin k → α) × (ℕ → α)` to `ℕ → α`. -/
@[fun_prop]
lemma continuous_splitAt [TopologicalSpace α] (k : ℕ) :
    Continuous (fun p : (Fin k → α) × (ℕ → α) ↦ splitAt k p.1 p.2) :=
  continuous_pi fun n ↦ by
    by_cases hn : n < k
    · simp only [splitAt_lt _ _ hn]
      exact (continuous_apply (⟨n, hn⟩ : Fin k)).comp continuous_fst
    · simp only [splitAt_of_not_lt _ _ hn]
      exact (continuous_apply (n - k)).comp continuous_snd

/-- Splitting homeomorphism `((Fin k → ℕ → Bool) × (ℕ → ℕ → Bool)) ≃ₜ (ℕ → ℕ → Bool)`
determined by `splitAt k`. -/
def splitAtHomeomorph (k : ℕ) :
    ((Fin k → ℕ → Bool) × (ℕ → ℕ → Bool)) ≃ₜ (ℕ → ℕ → Bool) where
  toFun p := splitAt k p.1 p.2
  invFun x := (Descriptive.eZeroProj k x, fun n ↦ x (k + n))
  left_inv := fun ⟨a, b⟩ ↦
    Prod.ext (eZeroProj_splitAt k a b) (funext fun n ↦ splitAt_add k n a b)
  right_inv x := splitAt_prefix_tail k x
  continuous_toFun := continuous_splitAt k
  continuous_invFun := (Descriptive.continuous_eZeroProj k).prodMk
    (continuous_pi fun n ↦ continuous_apply (k + n))

/-- Definitional equation for `splitAtHomeomorph`. -/
lemma splitAtHomeomorph_def (k : ℕ) :
    (splitAtHomeomorph k :
      ((Fin k → ℕ → Bool) × (ℕ → ℕ → Bool)) → (ℕ → ℕ → Bool)) =
      fun p ↦ splitAt k p.1 p.2 := by rfl

/-- Forward application formula for `splitAtHomeomorph`. -/
@[simp, grind =]
lemma splitAtHomeomorph_apply (k : ℕ) (p : (Fin k → ℕ → Bool) × (ℕ → ℕ → Bool)) :
    splitAtHomeomorph k p = splitAt k p.1 p.2 := by rfl

/-- Inverse application formula for `splitAtHomeomorph`. -/
@[simp, grind =]
lemma splitAtHomeomorph_symm_apply (k : ℕ) (x : ℕ → ℕ → Bool) :
    (splitAtHomeomorph k).symm x = (Descriptive.eZeroProj k x, fun n ↦ x (k + n)) := by rfl

/-- Index type representing `k ⊔ (ℕ \ k) ⊔ (ℕ \ k)` for pairs sharing a length-`k` prefix. -/
abbrev TripleIndex (k : ℕ) : Type := Fin k ⊕ ℕ ⊕ ℕ

/-- Map a triple configuration `p : TripleIndex k → ℕ → Bool` to the pair
`(splitAt k a b, splitAt k a c)` sharing the `Fin k` prefix `a`. -/
def tripleToPair (k : ℕ) (p : TripleIndex k → ℕ → Bool) :
    (ℕ → ℕ → Bool) × (ℕ → ℕ → Bool) :=
  (splitAt k (fun i ↦ p (.inl i)) (fun n ↦ p (.inr (.inl n))),
   splitAt k (fun i ↦ p (.inl i)) (fun n ↦ p (.inr (.inr n))))

/-- Definitional equation for `tripleToPair`. -/
lemma tripleToPair_def (k : ℕ) (p : TripleIndex k → ℕ → Bool) :
    tripleToPair k p =
      (splitAt k (fun i ↦ p (.inl i)) (fun n ↦ p (.inr (.inl n))),
       splitAt k (fun i ↦ p (.inl i)) (fun n ↦ p (.inr (.inr n)))) := by rfl

/-- First coordinate of `tripleToPair k p`. -/
@[simp, grind =]
lemma tripleToPair_fst (k : ℕ) (p : TripleIndex k → ℕ → Bool) :
    (tripleToPair k p).1 = splitAt k (fun i ↦ p (.inl i)) (fun n ↦ p (.inr (.inl n))) := by rfl

/-- Second coordinate of `tripleToPair k p`. -/
@[simp, grind =]
lemma tripleToPair_snd (k : ℕ) (p : TripleIndex k → ℕ → Bool) :
    (tripleToPair k p).2 = splitAt k (fun i ↦ p (.inl i)) (fun n ↦ p (.inr (.inr n))) := by rfl

/-- Continuity of `tripleToPair k`. -/
@[fun_prop]
lemma continuous_tripleToPair (k : ℕ) : Continuous (tripleToPair k) := by
  have hp : Continuous (fun p : TripleIndex k → ℕ → Bool ↦ fun i : Fin k ↦ p (.inl i)) :=
    continuous_pi fun i ↦ continuous_apply (Sum.inl i : TripleIndex k)
  have h1 : Continuous (fun p : TripleIndex k → ℕ → Bool ↦ fun n : ℕ ↦ p (.inr (.inl n))) :=
    continuous_pi fun n ↦ continuous_apply (Sum.inr (Sum.inl n) : TripleIndex k)
  have h2 : Continuous (fun p : TripleIndex k → ℕ → Bool ↦ fun n : ℕ ↦ p (.inr (.inr n))) :=
    continuous_pi fun n ↦ continuous_apply (Sum.inr (Sum.inr n) : TripleIndex k)
  exact ((continuous_splitAt (α := ℕ → Bool) k).comp (hp.prodMk h1)).prodMk
    ((continuous_splitAt (α := ℕ → Bool) k).comp (hp.prodMk h2))

private def tripleHomeomorph (k : ℕ) :
    ((Fin k → ℕ → Bool) × (ℕ → ℕ → Bool) × (ℕ → ℕ → Bool)) ≃ₜ
      (TripleIndex k → ℕ → Bool) where
  toFun q x := match x with
    | .inl i => q.1 i
    | .inr (.inl n) => q.2.1 n
    | .inr (.inr n) => q.2.2 n
  invFun p :=
    (fun i ↦ p (.inl i), fun n ↦ p (.inr (.inl n)), fun n ↦ p (.inr (.inr n)))
  left_inv _ := rfl
  right_inv p := funext fun x ↦ by rcases x with i | n | n <;> rfl
  continuous_toFun := continuous_pi fun x ↦ by
    rcases x with i | n | n
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply n).comp (continuous_fst.comp continuous_snd)
    · exact (continuous_apply n).comp (continuous_snd.comp continuous_snd)
  continuous_invFun :=
    (continuous_pi fun i ↦ continuous_apply (Sum.inl i : TripleIndex k)).prodMk
      ((continuous_pi fun n ↦ continuous_apply (Sum.inr (Sum.inl n) : TripleIndex k)).prodMk
        (continuous_pi fun n ↦ continuous_apply (Sum.inr (Sum.inr n) : TripleIndex k)))

@[simp] private lemma tripleHomeomorph_apply_inl (k : ℕ)
    (q : (Fin k → ℕ → Bool) × (ℕ → ℕ → Bool) × (ℕ → ℕ → Bool)) (i : Fin k) :
    tripleHomeomorph k q (.inl i) = q.1 i := by rfl

@[simp] private lemma tripleHomeomorph_apply_inr_inl (k : ℕ)
    (q : (Fin k → ℕ → Bool) × (ℕ → ℕ → Bool) × (ℕ → ℕ → Bool)) (n : ℕ) :
    tripleHomeomorph k q (.inr (.inl n)) = q.2.1 n := by rfl

@[simp] private lemma tripleHomeomorph_apply_inr_inr (k : ℕ)
    (q : (Fin k → ℕ → Bool) × (ℕ → ℕ → Bool) × (ℕ → ℕ → Bool)) (n : ℕ) :
    tripleHomeomorph k q (.inr (.inr n)) = q.2.2 n := by rfl

private lemma tripleToPair_smul (k : ℕ) (g : TripleIndex k → Descriptive.BitFlip ℕ)
    (p : TripleIndex k → ℕ → Bool) :
    tripleToPair k (g • p) =
      (splitAt k (fun i ↦ g (.inl i)) (fun n ↦ g (.inr (.inl n))) • (tripleToPair k p).1,
       splitAt k (fun i ↦ g (.inl i)) (fun n ↦ g (.inr (.inr n))) • (tripleToPair k p).2) := by
  ext n b <;> by_cases hn : n < k <;> simp [hn, splitAt_of_not_lt]

private lemma eZeroNat_smul_left (g : ℕ → Descriptive.BitFlip ℕ) (x : ℕ → ℕ → Bool) :
    Descriptive.eZeroNat (g • x) x := fun n ↦ by
  rw [← Descriptive.orbitRel_bitFlip_nat_eq_eZero, MulAction.orbitRel_apply]
  exact MulAction.mem_orbit (x n) (g n)

end CoordinateSplit

/-! ### 2. Pullback $E_0^k$ hierarchy and Lemma 3.3 (`exists_mem_residual_triple_not_rel`) -/

section GenericsInequivalent

/-- Every `Descriptive.eZeroNat` equivalence implies equivalence in the pullback of
`Descriptive.eZeroFin k` along `Descriptive.eZeroProj k`. -/
theorem eZeroNat_le_comap_eZeroFin (k : ℕ) :
    Descriptive.eZeroNat ≤ (Descriptive.eZeroFin k).comap (Descriptive.eZeroProj k) :=
  fun _ _ h i ↦ h i.1

/-- The pullback equivalence relations `(Descriptive.eZeroFin k).comap (Descriptive.eZeroProj k)`
form an antitone (descending) chain in `k : ℕ`. -/
theorem comap_eZeroFin_antitone :
    Antitone (fun k : ℕ ↦ (Descriptive.eZeroFin k).comap (Descriptive.eZeroProj k)) :=
  fun _ _ hle _ _ h i ↦ h ⟨i.1, lt_of_lt_of_le i.2 hle⟩

/-- If an analytic equivalence relation `E` on `ℕ → ℕ → Bool` extends `Descriptive.eZeroNat` and
fails to extend `Descriptive.eZeroFin k` (pulled back along `Descriptive.eZeroProj k`) on any
comeager set for every `k : ℕ`, then for every `k : ℕ`,
`{p : TripleIndex k → ℕ → Bool | ¬ E (tripleToPair k p).1 (tripleToPair k p).2}` is comeager in
`TripleIndex k → ℕ → Bool`. -/
theorem exists_mem_residual_triple_not_rel
    {E : Setoid (ℕ → ℕ → Bool)}
    (hE : MeasureTheory.AnalyticSet {p : (ℕ → ℕ → Bool) × (ℕ → ℕ → Bool) | E p.1 p.2})
    (hExt : Descriptive.eZeroNat ≤ E)
    (hno : ¬ ∃ (k : ℕ) (C : Set (ℕ → ℕ → Bool)), C ∈ residual (ℕ → ℕ → Bool) ∧
      ∀ x ∈ C, ∀ y ∈ C,
        Descriptive.eZeroFin k (Descriptive.eZeroProj k x) (Descriptive.eZeroProj k y) → E x y)
    (k : ℕ) :
    {p : TripleIndex k → ℕ → Bool | ¬ E (tripleToPair k p).1 (tripleToPair k p).2} ∈
      residual (TripleIndex k → ℕ → Bool) := by
  let A : Set (TripleIndex k → ℕ → Bool) :=
    {p | ¬ E (tripleToPair k p).1 (tripleToPair k p).2}
  let B : Set (TripleIndex k → ℕ → Bool) := Aᶜ
  by_contra hA
  have : PolishSpace (TripleIndex k → ℕ → Bool) := polishSpace_pi_cantor (TripleIndex k)
  have hB_an : MeasureTheory.AnalyticSet B := by
    have hpre : tripleToPair k ⁻¹' {q : (ℕ → ℕ → Bool) × (ℕ → ℕ → Bool) | E q.1 q.2} = B := by
      ext p; simp [B, A]
    rw [← hpre]
    exact hE.preimage (continuous_tripleToPair k)
  have hB_bm : BaireMeasurableSet B := hB_an.baireMeasurableSet
  let Γ := Descriptive.finSuppBitFlip ℕ (TripleIndex k)
  have hB_inv : Quotient.mk (MulAction.orbitRel Γ (TripleIndex k → ℕ → Bool)) ⁻¹'
      (Quotient.mk (MulAction.orbitRel Γ (TripleIndex k → ℕ → Bool)) '' B) = B := by
    refine Subset.antisymm (fun p' ⟨p, hpB, hrel⟩ ↦ ?_) (subset_preimage_image _ _)
    obtain ⟨γ, rfl⟩ := Quotient.exact hrel.symm
    have hsmul := tripleToPair_smul k γ.1 p
    have hE1 : E (tripleToPair k (γ.1 • p)).1 (tripleToPair k p).1 := by
      rw [hsmul]; exact hExt (eZeroNat_smul_left _ _)
    have hE2 : E (tripleToPair k (γ.1 • p)).2 (tripleToPair k p).2 := by
      rw [hsmul]; exact hExt (eZeroNat_smul_left _ _)
    simp only [B, A, mem_compl_iff, mem_ofPred_eq, not_not] at hpB ⊢
    exact E.trans hE1 (E.trans hpB (E.symm hE2))
  have hB_res : B ∈ residual (TripleIndex k → ℕ → Bool) := by
    rcases MulAction.isMeagre_or_mem_residual_of_orbitRel_invariant hB_bm hB_inv with hmeag | hres
    · have hA_mem : A ∈ residual (TripleIndex k → ℕ → Bool) := by
        simpa [B, IsMeagre, compl_compl] using hmeag
      exact False.elim (hA hA_mem)
    · exact hres
  let e : ((ℕ → ℕ → Bool) × (ℕ → ℕ → Bool)) ≃ₜ (TripleIndex k → ℕ → Bool) :=
    ((splitAtHomeomorph k).symm.prodCongr (.refl (ℕ → ℕ → Bool))).trans
      ((Homeomorph.prodAssoc (Fin k → ℕ → Bool) (ℕ → ℕ → Bool) (ℕ → ℕ → Bool)).trans
        (tripleHomeomorph k))
  have he_pair : ∀ x z : ℕ → ℕ → Bool,
      tripleToPair k (e (x, z)) = (x, splitAt k (Descriptive.eZeroProj k x) z) := fun x z ↦ by
    refine Prod.ext ?_ ?_
    · rw [tripleToPair_fst]
      have h1 : (fun i : Fin k ↦ e (x, z) (.inl i)) = fun i : Fin k ↦ x i.1 := by
        ext i b; simp [e, Homeomorph.prodAssoc]
      have h2 : (fun n : ℕ ↦ e (x, z) (.inr (.inl n))) = fun n : ℕ ↦ x (k + n) := by
        ext m b; simp [e, Homeomorph.prodAssoc]
      rw [h1, h2, splitAt_prefix_tail k x]
    · rw [tripleToPair_snd]
      have h1 : (fun i : Fin k ↦ e (x, z) (.inl i)) = Descriptive.eZeroProj k x := by
        ext i b; simp [e, Homeomorph.prodAssoc]
      have h2 : (fun n : ℕ ↦ e (x, z) (.inr (.inr n))) = z := by
        ext m b; simp [e, Homeomorph.prodAssoc]
      rw [h1, h2]
  have he_res : e ⁻¹' B ∈ residual ((ℕ → ℕ → Bool) × (ℕ → ℕ → Bool)) :=
    tendsto_residual_of_isOpenMap e.continuous e.isOpenMap hB_res
  have : PolishSpace (ℕ → ℕ → Bool) := polishSpace_pi_cantor ℕ
  let C : Set (ℕ → ℕ → Bool) := {x | ∀ᵇ z : ℕ → ℕ → Bool, e (x, z) ∈ B}
  have hC_res : C ∈ residual (ℕ → ℕ → Bool) :=
    TauCeti.eventually_eventually_left_of_mem_residual he_res
  refine hno ⟨k, C, hC_res, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨z, hzx, hzy⟩ := (dense_of_mem_residual (inter_mem hx hy)).nonempty
  have hEx : E x (splitAt k (Descriptive.eZeroProj k x) z) := by
    have hmem : E (tripleToPair k (e (x, z))).1 (tripleToPair k (e (x, z))).2 := by
      simpa [B, A] using hzx
    rwa [he_pair x z] at hmem
  have hEy : E y (splitAt k (Descriptive.eZeroProj k y) z) := by
    have hmem : E (tripleToPair k (e (y, z))).1 (tripleToPair k (e (y, z))).2 := by
      simpa [B, A] using hzy
    rwa [he_pair y z] at hmem
  have hEz : E (splitAt k (Descriptive.eZeroProj k x) z)
      (splitAt k (Descriptive.eZeroProj k y) z) := by
    refine hExt fun n ↦ ?_
    by_cases hn : n < k
    · rw [splitAt_lt _ _ hn, splitAt_lt _ _ hn]
      exact hxy ⟨n, hn⟩
    · rw [splitAt_of_not_lt _ _ hn, splitAt_of_not_lt _ _ hn]
  exact E.trans hEx (E.trans hEz (E.symm hEy))

end GenericsInequivalent

/-! ### 3. Target sets `D_{k,m}`, Claim 3.6, and Theorem 3.2 (`main_dichotomy_reformulated`) -/

section StageTargetsAndDichotomy

/-- Finite coordinate subset `Y_{k,m} ⊆ TripleIndex k` used at stage `m` of the construction. -/
def Y_km (k m : ℕ) : Set (TripleIndex k) :=
  {x : TripleIndex k | match x with
    | .inl _ => True
    | .inr (.inl j) => j < m - k
    | .inr (.inr j) => j < m - k}

/-- Definitional equation for `Y_km`. -/
lemma Y_km_def (k m : ℕ) :
    Y_km k m = {x : TripleIndex k | match x with
      | .inl _ => True
      | .inr (.inl j) => j < m - k
      | .inr (.inr j) => j < m - k} := by rfl

/-- Membership characterization for `Y_km`. -/
@[simp, grind =]
lemma mem_Y_km_iff {k m : ℕ} {x : TripleIndex k} :
    x ∈ Y_km k m ↔ match x with
      | .inl _ => True
      | .inr (.inl j) => j < m - k
      | .inr (.inr j) => j < m - k := Iff.rfl

/-- Every stage coordinate set `Y_km k m` is finite. -/
lemma finite_Y_km (k m : ℕ) : (Y_km k m).Finite := by
  have heq : Y_km k m =
      (Sum.inl '' (univ : Set (Fin k))) ∪
        ((Sum.inr ∘ Sum.inl) '' {j : ℕ | j < m - k}) ∪
        ((Sum.inr ∘ Sum.inr) '' {j : ℕ | j < m - k}) := by
    ext x
    rcases x with i | j | j <;> simp
  rw [heq]
  exact ((finite_univ.image _).union ((Set.finite_lt_nat _).image _)).union
    ((Set.finite_lt_nat _).image _)

/-- Ambient product space `(Fin k → ℕ → Bool) × (Fin (m - k) → (ℕ → Bool) × (ℕ → Bool))`
at stage `(k, m)`. -/
abbrev StageSpace (k m : ℕ) : Type :=
  (Fin k → ℕ → Bool) × (Fin (m - k) → (ℕ → Bool) × (ℕ → Bool))

/-- Homeomorphism identifying `StageSpace k m` with `Y_km k m → ℕ → Bool`. -/
def stageEquiv (k m : ℕ) : StageSpace k m ≃ₜ (Y_km k m → ℕ → Bool) where
  toFun q y := match hy : y.1 with
    | .inl i => q.1 i
    | .inr (.inl j) => (q.2 ⟨j, by have h := mem_Y_km_iff.mp y.2; simpa [hy] using h⟩).1
    | .inr (.inr j) => (q.2 ⟨j, by have h := mem_Y_km_iff.mp y.2; simpa [hy] using h⟩).2
  invFun a :=
    (fun i ↦ a ⟨.inl i, mem_Y_km_iff.mpr trivial⟩,
     fun j ↦ (a ⟨.inr (.inl j.1), mem_Y_km_iff.mpr j.2⟩,
       a ⟨.inr (.inr j.1), mem_Y_km_iff.mpr j.2⟩))
  left_inv q := Prod.ext rfl (funext fun _ ↦ Prod.ext rfl rfl)
  right_inv a := funext fun ⟨x, hx⟩ ↦ by rcases x with i | j | j <;> rfl
  continuous_toFun := continuous_pi fun ⟨x, hx⟩ ↦ by
    rcases x with i | j | j
    · exact (continuous_apply i).comp continuous_fst
    · have hj : j < m - k := mem_Y_km_iff.mp hx
      exact continuous_fst.comp ((continuous_apply (⟨j, hj⟩ : Fin (m - k))).comp continuous_snd)
    · have hj : j < m - k := mem_Y_km_iff.mp hx
      exact continuous_snd.comp ((continuous_apply (⟨j, hj⟩ : Fin (m - k))).comp continuous_snd)
  continuous_invFun :=
    (continuous_pi fun i ↦
      continuous_apply (⟨.inl i, mem_Y_km_iff.mpr trivial⟩ : Y_km k m)).prodMk
      (continuous_pi fun j ↦
        (continuous_apply (⟨.inr (.inl j.1), mem_Y_km_iff.mpr j.2⟩ : Y_km k m)).prodMk
          (continuous_apply (⟨.inr (.inr j.1), mem_Y_km_iff.mpr j.2⟩ : Y_km k m)))

/-- Forward evaluation of `stageEquiv` on `.inl i`. -/
@[simp, grind =]
lemma stageEquiv_apply_inl (k m : ℕ) (q : StageSpace k m) (i : Fin k)
    (hi : (.inl i : TripleIndex k) ∈ Y_km k m) :
    stageEquiv k m q ⟨.inl i, hi⟩ = q.1 i := by rfl

/-- Forward evaluation of `stageEquiv` on `.inr (.inl j)`. -/
@[simp, grind =]
lemma stageEquiv_apply_inr_inl (k m : ℕ) (q : StageSpace k m) {j : ℕ}
    (hj : (.inr (.inl j) : TripleIndex k) ∈ Y_km k m) :
    stageEquiv k m q ⟨.inr (.inl j), hj⟩ = (q.2 ⟨j, mem_Y_km_iff.mp hj⟩).1 := by rfl

/-- Forward evaluation of `stageEquiv` on `.inr (.inr j)`. -/
@[simp, grind =]
lemma stageEquiv_apply_inr_inr (k m : ℕ) (q : StageSpace k m) {j : ℕ}
    (hj : (.inr (.inr j) : TripleIndex k) ∈ Y_km k m) :
    stageEquiv k m q ⟨.inr (.inr j), hj⟩ = (q.2 ⟨j, mem_Y_km_iff.mp hj⟩).2 := by rfl

/-- Target set `D_{k,m} ⊆ StageSpace k m` consisting of finite tuples whose `Y_km k m`-slices
in `Ck` stay comeager under all bit-flip twists `γ : Descriptive.finSuppBitFlip ℕ (Y_km k m)`. -/
def D_km (k m : ℕ) (Ck : Set (TripleIndex k → ℕ → Bool)) : Set (StageSpace k m) :=
  ⋂ γ : Descriptive.finSuppBitFlip ℕ (Y_km k m),
    {q : StageSpace k m |
      fiberSlice Ck (Y_km k m) (γ.1 • stageEquiv k m q) ∈
        residual ({y : TripleIndex k // y ∉ Y_km k m} → ℕ → Bool)}

private lemma mem_D_km_iff {k m : ℕ} {Ck : Set (TripleIndex k → ℕ → Bool)}
    {q : StageSpace k m} :
    q ∈ D_km k m Ck ↔
      ∀ γ : Descriptive.finSuppBitFlip ℕ (Y_km k m),
        fiberSlice Ck (Y_km k m) (γ.1 • stageEquiv k m q) ∈
          residual ({y : TripleIndex k // y ∉ Y_km k m} → ℕ → Bool) := by
  simp [D_km]

/-- Whenever `Ck` is comeager in `TripleIndex k → ℕ → Bool`, `D_km k m Ck` is comeager in
`StageSpace k m`. -/
theorem mem_residual_D_km {k m : ℕ} {Ck : Set (TripleIndex k → ℕ → Bool)}
    (hCk : Ck ∈ residual (TripleIndex k → ℕ → Bool)) :
    D_km k m Ck ∈ residual (StageSpace k m) := by
  rw [D_km]
  refine countable_iInter_mem.mpr fun γ ↦ ?_
  let actHomeo : (Y_km k m → ℕ → Bool) ≃ₜ (Y_km k m → ℕ → Bool) :=
    { toFun := fun a ↦ γ.1 • a
      invFun := fun a ↦ γ.1⁻¹ • a
      left_inv := fun a ↦ inv_smul_smul γ.1 a
      right_inv := fun a ↦ smul_inv_smul γ.1 a
      continuous_toFun := continuous_const_smul γ.1
      continuous_invFun := continuous_const_smul γ.1⁻¹ }
  let ψ : (StageSpace k m × ({y : TripleIndex k // y ∉ Y_km k m} → ℕ → Bool)) ≃ₜ
      (TripleIndex k → ℕ → Bool) :=
    (((stageEquiv k m).trans actHomeo).prodCongr (.refl _)).trans (spliceHomeomorph (Y_km k m))
  have hψ_res : ψ ⁻¹' Ck ∈
      residual (StageSpace k m × ({y : TripleIndex k // y ∉ Y_km k m} → ℕ → Bool)) :=
    tendsto_residual_of_isOpenMap ψ.continuous ψ.isOpenMap hCk
  have hKU : ∀ᵇ q : StageSpace k m, ∀ᵇ b : ({y : TripleIndex k // y ∉ Y_km k m} → ℕ → Bool),
      ψ (q, b) ∈ Ck :=
    TauCeti.eventually_eventually_left_of_mem_residual hψ_res
  refine mem_of_superset hKU fun q hq ↦ ?_
  dsimp only [mem_ofPred_eq] at hq ⊢
  exact hq.mono fun b hb ↦ (mem_fiberSlice_iff).mpr (by simpa [ψ, actHomeo] using hb)

private lemma not_rel_of_prefix_eq_not_eZero
    {E : Setoid (ℕ → ℕ → Bool)} (hExt : Descriptive.eZeroNat ≤ E)
    {k : ℕ} {Ck : Set (TripleIndex k → ℕ → Bool)}
    (hCk_Gδ : IsGδ Ck)
    (hCk_sub : ∀ p ∈ Ck, ¬ E (tripleToPair k p).1 (tripleToPair k p).2)
    {α : ∀ n : ℕ, (ℕ → Fin (n + 1) → Bool) → (ℕ → Bool)}
    {f : (ℕ → ℕ → Bool) → (ℕ → ℕ → Bool)}
    (hfα : ∀ (z : ℕ → ℕ → Bool) (n : ℕ), f z n = α n (fun r i ↦ z i.1 r))
    {x y : ℕ → ℕ → Bool}
    (hprefix : ∀ i : Fin k, x i.1 = y i.1)
    (hgen : ∀ m : ℕ, k < m →
      (fun i : Fin k ↦ f x i.1, fun i : Fin (m - k) ↦ (f x (k + i.1), f y (k + i.1))) ∈
        D_km k m Ck) :
    ¬ E (f x) (f y) := by
  classical
  have hfx_fy_prefix : ∀ i : Fin k, f x i.1 = f y i.1 := fun i ↦ by
    rw [hfα x i.1, hfα y i.1]
    congr 1
    ext r j
    exact congrFun (hprefix ⟨j.1, lt_of_lt_of_le j.2 i.2⟩) r
  let ζ : TripleIndex k → ℕ → Bool :=
    tripleHomeomorph k (Descriptive.eZeroProj k (f x), fun n ↦ f x (k + n), fun n ↦ f y (k + n))
  have hζ_pair : tripleToPair k ζ = (f x, f y) := by
    refine Prod.ext ?_ ?_
    · rw [tripleToPair_fst]
      have h1 : (fun i : Fin k ↦ ζ (.inl i)) = fun i : Fin k ↦ f x i.1 := by
        ext i b; simp [ζ]
      have h2 : (fun n : ℕ ↦ ζ (.inr (.inl n))) = fun n : ℕ ↦ f x (k + n) := by
        ext m b; simp [ζ]
      rw [h1, h2, splitAt_prefix_tail k (f x)]
    · rw [tripleToPair_snd]
      have h1 : (fun i : Fin k ↦ ζ (.inl i)) = fun i : Fin k ↦ f y i.1 :=
        funext fun i ↦ by rw [← hfx_fy_prefix i]; simp [ζ]
      have h2 : (fun n : ℕ ↦ ζ (.inr (.inr n))) = fun n : ℕ ↦ f y (k + n) := by
        ext m b; simp [ζ]
      rw [h1, h2, splitAt_prefix_tail k (f y)]
  have hslice : ∀ (Y₀ : Set (TripleIndex k)), Y₀.Finite →
      ∀ γ_full : Descriptive.finSuppBitFlip ℕ (TripleIndex k),
        (fiberSlice Ck Y₀ (restrictOn Y₀ (γ_full.1 • ζ))).Nonempty := by
    intro Y₀ hY₀ γ_full
    let idxBound : TripleIndex k → ℕ := fun z ↦ match z with
      | .inl _ => 0
      | .inr (.inl j) => j + 1
      | .inr (.inr j) => j + 1
    let S : ℕ := hY₀.toFinset.sup idxBound
    let m : ℕ := max (k + 1) (k + S)
    have hkm : k < m := lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _)
    have hm_ge : k + S ≤ m := le_max_right (k + 1) (k + S)
    have hY_sub : Y₀ ⊆ Y_km k m := fun z hz ↦ by
      have hle : idxBound z ≤ S := Finset.le_sup (hY₀.mem_toFinset.mpr hz)
      rcases z with i | j | j
      · exact mem_Y_km_iff.mpr trivial
      · exact mem_Y_km_iff.mpr (by change j + 1 ≤ S at hle; omega)
      · exact mem_Y_km_iff.mpr (by change j + 1 ≤ S at hle; omega)
    have : Finite (Y_km k m) := (finite_Y_km k m).to_subtype
    let γ : Descriptive.finSuppBitFlip ℕ (Y_km k m) :=
      ⟨restrictOn (Y_km k m) γ_full.1, Set.toFinite _⟩
    have hmem_D := mem_D_km_iff.mp (hgen m hkm) γ
    have hstage_eq :
        stageEquiv k m
            (fun i : Fin k ↦ f x i.1, fun i : Fin (m - k) ↦ (f x (k + i.1), f y (k + i.1))) =
          restrictOn (Y_km k m) ζ := by
      ext ⟨z, hz⟩ n
      rcases z with i | j | j
      · rw [stageEquiv_apply_inl k m _ i hz, restrictOn_apply]
        simp [ζ]
      · rw [stageEquiv_apply_inr_inl k m _ hz, restrictOn_apply]
        simp [ζ]
      · rw [stageEquiv_apply_inr_inr k m _ hz, restrictOn_apply]
        simp [ζ]
    have hsmul_eq : γ.1 • stageEquiv k m
          (fun i : Fin k ↦ f x i.1, fun i : Fin (m - k) ↦ (f x (k + i.1), f y (k + i.1))) =
        restrictOn (Y_km k m) (γ_full.1 • ζ) := by
      rw [hstage_eq, restrictOn_smul]
    rw [hsmul_eq] at hmem_D
    have : Nonempty ({y : TripleIndex k // y ∉ Y_km k m} → ℕ → Bool) := ⟨fun _ _ ↦ false⟩
    exact nonempty_fiberSlice_of_subset hY_sub (γ_full.1 • ζ)
      (dense_of_mem_residual hmem_D).nonempty
  obtain ⟨g, hg⟩ := exists_smul_mem_of_isGδ hCk_Gδ hslice
  have hnotE := hCk_sub (g • ζ) hg
  have hsmul := tripleToPair_smul k g ζ
  have hE1 : E (tripleToPair k (g • ζ)).1 (f x) := by
    rw [hsmul, hζ_pair]; exact hExt (eZeroNat_smul_left _ _)
  have hE2 : E (tripleToPair k (g • ζ)).2 (f y) := by
    rw [hsmul, hζ_pair]; exact hExt (eZeroNat_smul_left _ _)
  intro hfxy
  exact hnotE (E.trans hE1 (E.trans hfxy (E.symm hE2)))

private lemma not_rel_of_not_eZeroNat
    {E : Setoid (ℕ → ℕ → Bool)} (hExt : Descriptive.eZeroNat ≤ E)
    {f : (ℕ → ℕ → Bool) → (ℕ → ℕ → Bool)}
    (hf_hom : Descriptive.eZeroNat.IsBorelHom Descriptive.eZeroNat f)
    (hclaim : ∀ (k : ℕ) (x y : ℕ → ℕ → Bool),
      (∀ i : Fin k, x i.1 = y i.1) → ¬ TauCeti.eZero (x k) (y k) → ¬ E (f x) (f y))
    {x y : ℕ → ℕ → Bool} (hxy : ¬ Descriptive.eZeroNat x y) :
    ¬ E (f x) (f y) := by
  classical
  have hex : ∃ n : ℕ, ¬ TauCeti.eZero (x n) (y n) := by
    rw [Descriptive.eZeroNat_rel] at hxy
    push Not at hxy
    exact hxy
  let k : ℕ := Nat.find hex
  have hk_ne : ¬ TauCeti.eZero (x k) (y k) := Nat.find_spec hex
  have hk_lt : ∀ i : Fin k, TauCeti.eZero (x i.1) (y i.1) := fun i ↦ by
    by_contra hi
    exact Nat.find_min hex i.2 hi
  let x' : ℕ → ℕ → Bool := fun n ↦ if n < k then y n else x n
  have hx'x : Descriptive.eZeroNat x' x := fun n ↦ by
    dsimp [x']
    split_ifs with hn
    · exact TauCeti.eZero.symm (hk_lt ⟨n, hn⟩)
    · exact TauCeti.eZero.refl _
  have hprefix : ∀ i : Fin k, x' i.1 = y i.1 := fun i ↦ by
    dsimp [x']
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot i.2)
  have hne' : ¬ TauCeti.eZero (x' k) (y k) := by
    have hxk : x' k = x k := by
      dsimp [x']
      exact ite_eq_right_iff.mpr fun hlt ↦ False.elim (lt_irrefl k hlt)
    rwa [hxk]
  have hnot_fx'y : ¬ E (f x') (f y) := hclaim k x' y hprefix hne'
  have hE_fx'x : E (f x') (f x) := hExt (hf_hom.map_rel hx'x)
  intro hE_fxy
  exact hnot_fx'y (E.trans hE_fx'x hE_fxy)

/-- **Subsection 3.3–3.4 reduction construction & Claim 3.6**: under the standing assumptions of
Subsections 3.2–3.4 (`E` analytic extending `Descriptive.eZeroNat` and no comeager set on which `E`
extends `Descriptive.eZeroFin k`), there exists a continuous Borel endomorphism `f` of
`Descriptive.eZeroNat` separating all pairs `x, y` agreeing on `Fin k` with
`¬ TauCeti.eZero (x k) (y k)` (`Claim 3.6`), and hence Borel-reducing `Descriptive.eZeroNat` to
`E`. -/
theorem exists_borelReduction_eZeroNat_of_not_eventually_eZeroFin
    {E : Setoid (ℕ → ℕ → Bool)}
    (hE : MeasureTheory.AnalyticSet {p : (ℕ → ℕ → Bool) × (ℕ → ℕ → Bool) | E p.1 p.2})
    (hExt : Descriptive.eZeroNat ≤ E)
    (hno : ¬ ∃ (k : ℕ) (C : Set (ℕ → ℕ → Bool)), C ∈ residual (ℕ → ℕ → Bool) ∧
      ∀ x ∈ C, ∀ y ∈ C,
        Descriptive.eZeroFin k (Descriptive.eZeroProj k x) (Descriptive.eZeroProj k y) →
        E x y) :
    ∃ f : (ℕ → ℕ → Bool) → (ℕ → ℕ → Bool),
      Continuous f ∧
      Descriptive.eZeroNat.IsBorelHom Descriptive.eZeroNat f ∧
      (∀ (k : ℕ) (x y : ℕ → ℕ → Bool),
        (∀ i : Fin k, x i.1 = y i.1) → ¬ TauCeti.eZero (x k) (y k) → ¬ E (f x) (f y)) ∧
      (∀ x y : ℕ → ℕ → Bool, Descriptive.eZeroNat x y ↔ E (f x) (f y)) := by
  choose C' hC'_sub hC'_Gδ hC'_res using fun k : ℕ ↦
    TauCeti.exists_isGδ_subset_mem_residual (exists_mem_residual_triple_not_rel hE hExt hno k)
  let D : ∀ k m : ℕ, k < m → Set (StageSpace k m) := fun k m _ ↦ D_km k m (C' k)
  have hD : ∀ (k m : ℕ) (hkm : k < m), D k m hkm ∈ residual (StageSpace k m) :=
    fun k _ _ ↦ mem_residual_D_km (hC'_res k)
  obtain ⟨α, f, -, -, -, -, hf_cont, hf_hom, hfα, hgen⟩ :=
    exists_borelHom_eZeroNat_of_mem_residual_stageTuple D hD
  have hclaim : ∀ (k : ℕ) (x y : ℕ → ℕ → Bool),
      (∀ i : Fin k, x i.1 = y i.1) → ¬ TauCeti.eZero (x k) (y k) → ¬ E (f x) (f y) :=
    fun k x y hprefix hne ↦
      not_rel_of_prefix_eq_not_eZero hExt (hC'_Gδ k) (hC'_sub k) hfα hprefix fun m hkm ↦ by
        have hmem := hgen x y k m hkm hprefix hne
        rwa [evalStageTuple_def] at hmem
  have hnot : ∀ {x y : ℕ → ℕ → Bool}, ¬ Descriptive.eZeroNat x y → ¬ E (f x) (f y) :=
    fun hxy ↦ not_rel_of_not_eZeroNat hExt hf_hom hclaim hxy
  refine ⟨f, hf_cont, hf_hom, hclaim, fun x y ↦ ⟨fun hxy ↦ hExt (hf_hom.map_rel hxy), ?_⟩⟩
  intro hfxy
  by_contra hnot_eZero
  exact hnot hnot_eZero hfxy

/-- Reformulated generic dichotomy for $E_0^{\mathbb{N}}$: every analytic equivalence relation `E`
on `ℕ → ℕ → Bool` extending `Descriptive.eZeroNat` either Borel-reduces `Descriptive.eZeroNat` or
admits `k : ℕ` and a comeager set `C ∈ residual (ℕ → ℕ → Bool)` on which `E` extends
`Descriptive.eZeroFin k` (pulled back via `Descriptive.eZeroProj k`). -/
theorem main_dichotomy_reformulated
    {E : Setoid (ℕ → ℕ → Bool)}
    (hE : MeasureTheory.AnalyticSet {p : (ℕ → ℕ → Bool) × (ℕ → ℕ → Bool) | E p.1 p.2})
    (hExt : Descriptive.eZeroNat ≤ E) :
    Descriptive.eZeroNat.BorelReducible E ∨
      ∃ (k : ℕ) (C : Set (ℕ → ℕ → Bool)), C ∈ residual (ℕ → ℕ → Bool) ∧
        ∀ x ∈ C, ∀ y ∈ C,
          Descriptive.eZeroFin k (Descriptive.eZeroProj k x) (Descriptive.eZeroProj k y) →
          E x y := by
  by_cases hres : ∃ (k : ℕ) (C : Set (ℕ → ℕ → Bool)), C ∈ residual (ℕ → ℕ → Bool) ∧
      ∀ x ∈ C, ∀ y ∈ C,
        Descriptive.eZeroFin k (Descriptive.eZeroProj k x) (Descriptive.eZeroProj k y) → E x y
  · exact Or.inr hres
  · obtain ⟨f, -, hf_hom, -, hred⟩ :=
      exists_borelReduction_eZeroNat_of_not_eventually_eZeroFin hE hExt hres
    exact Or.inl (Setoid.borelReducible_iff.mpr ⟨f, hf_hom.measurable, hred⟩)

end StageTargetsAndDichotomy

end Papers.arxiv_2408_01261
