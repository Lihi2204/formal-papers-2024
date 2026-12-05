module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Berele, Peter Danchev, Bridget Eileen
   Tenner, "Two-Term Polynomial Identities", arXiv:2407.09666, https://arxiv.org/abs/2407.09666.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09666.Defs
public import PaperLib.RingTheory.NoncommutativeGeometry.Abelianization
public import PaperLib.RingTheory.TwoSidedIdeal.Mul
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Data.Fin.Rev

import Mathlib.Algebra.BigOperators.Fin

/-! # Consequences of Two-Term Identities, Latyshev's Theorem, and Commutator Nilpotency
1. `thm:Consequences` (`main.tex:240-257`); 2. `thm:Latyshev` (`main.tex:270-308`);
3. Commutator nilpotency (`main.tex:104-107`). Errata: `thm:Consequences` needs closure. -/

public section

namespace Papers.arxiv_2407_09666

open Equiv (Perm swap)
open Equiv.Perm
  (viaEmbedding viaEmbedding_apply viaEmbedding_apply_of_notMem viaEmbeddingHom_apply)
open Fin (castSucc castAdd natAdd castAddEmb natAddEmb succEmb)
open NonUnitalFreeAlgebra (of permWord permWord_def permMonomial rename eval multilinearSubmodule
  permMonomial_mem_multilinearSubmodule rename_perm_permMonomial eval_permMonomial comp_eval
  mem_multilinearSubmodule_iff map_perm_permWord)
open NonUnitalAlgebra (ordinaryTIdeal mem_ordinaryTIdeal_iff ordinaryTIdeal_comp_nonUnitalAlgHom)
open FreeSemigroup (lift ofFin lift_ofFin_succ lift_of toFreeMonoid toFreeMonoid_ofFin
  toFreeMonoid_of recOnMul map_ofFin ofFin_inj length_mul length_ofFin length)
open FreeMonoid (toList_mul toList_of toList_ofList toList_map)
open MonoidAlgebra (single coeff_single single_mul_single coeff_add coeff_smul induction_linear)
open Function (update update_self update_of_ne comp_apply comp_id)
open Submodule (span subset_span span_induction span_mono span_le)
open Finset (sum_congr sum_eq_single sum_add_distrib)
open List (singleton_append mem_cons mem_ofFn count_cons)
open Subgroup (closure subset_closure closure_mono closure_le)
private abbrev FS := FreeSemigroup
private abbrev NFA := NonUnitalFreeAlgebra
private abbrev PFin (k : ℕ) := Perm (Fin k)
private abbrev fsOf := @FreeSemigroup.of
private abbrev fsMap := @FreeSemigroup.map

/-! ### 1. Iterated `permStep`, `extractMultilinear`, and `thm:Consequences` -/
section IteratedPermStep
open scoped Pointwise
private inductive IPSM {n : ℕ} (S : Set (PFin n)) : ∀ {k : ℕ}, PFin k → Prop
  | base_mem {σ : PFin n} (hσ : σ ∈ S) : IPSM S σ
  | base_inv {σ : PFin n} (hσ : σ ∈ S) : IPSM S σ⁻¹
  | step {k : ℕ} {τ : PFin k} (i : Fin (k + 2)) : IPSM S τ → IPSM S (permStep i τ)
private lemma le_ipsm {n : ℕ} {S : Set (PFin n)} : ∀ {k : ℕ} {τ : PFin k}, IPSM S τ → n ≤ k
  | _, _, .base_mem _ | _, _, .base_inv _ => le_rfl | _, _, .step _ h => (le_ipsm h).step
/-- Permutations in `Equiv.Perm (Fin k)` obtained from `S ∪ S⁻¹` by `k - n` `permStep` steps. -/
def iteratedPermStepSet {n : ℕ} (S : Set (Perm (Fin n))) {k : ℕ} (_hnk : n ≤ k) :
    Set (Perm (Fin k)) := {τ | IPSM S τ}
private abbrev IPS := @iteratedPermStepSet
theorem mem_iteratedPermStepSet_of_mem {n : ℕ} {S : Set (Perm (Fin n))} {σ : Perm (Fin n)}
    (hσ : σ ∈ S) : σ ∈ iteratedPermStepSet S le_rfl := IPSM.base_mem hσ
theorem mem_iteratedPermStepSet_of_inv_mem {n : ℕ} {S : Set (Perm (Fin n))} {σ : Perm (Fin n)}
    (hσ : σ⁻¹ ∈ S) : σ ∈ iteratedPermStepSet S le_rfl := inv_inv σ ▸ IPSM.base_inv hσ
theorem permStep_mem_iteratedPermStepSet {n k : ℕ} {hnk : n ≤ k} {S : Set (Perm (Fin n))}
    {τ : Perm (Fin k)} (hτ : τ ∈ iteratedPermStepSet S hnk) (i : Fin (k + 2)) :
    permStep i τ ∈ iteratedPermStepSet S (Nat.le_succ_of_le hnk) := IPSM.step i hτ
@[elab_as_elim] theorem iteratedPermStepSet_induction {n : ℕ} {S : Set (Perm (Fin n))}
    {p : ∀ {k : ℕ} (_hnk : n ≤ k), Perm (Fin k) → Prop} (base_mem : ∀ σ ∈ S, p le_rfl σ)
    (base_inv : ∀ σ ∈ S, p le_rfl σ⁻¹) (step : ∀ {k : ℕ} (hnk : n ≤ k) (i : Fin (k + 2))
      {τ : Perm (Fin k)}, τ ∈ iteratedPermStepSet S hnk → p hnk τ →
      p (Nat.le_succ_of_le hnk) (permStep i τ)) {k : ℕ} {hnk : n ≤ k} {τ : Perm (Fin k)}
    (hτ : τ ∈ iteratedPermStepSet S hnk) : p hnk τ :=
  let rec aux : ∀ {k} {τ : PFin k} (hτ : IPSM S τ), p (le_ipsm hτ) τ
    | _, _, .base_mem h => base_mem _ h | _, _, .base_inv h => base_inv _ h
    | _, _, .step i h₀ => step _ i h₀ (aux h₀)
  aux hτ
theorem iteratedPermStepSet_mono {n k : ℕ} (hnk : n ≤ k) {S T : Set (Perm (Fin n))}
    (hST : S ⊆ T) : iteratedPermStepSet S hnk ⊆ iteratedPermStepSet T hnk := fun _ ↦
  iteratedPermStepSet_induction (fun _ h ↦ IPSM.base_mem (hST h))
    (fun _ h ↦ IPSM.base_inv (hST h)) (fun _ i _ _ ↦ IPSM.step i)
theorem mem_iteratedPermStepSet_self {n : ℕ} (S : Set (Perm (Fin n))) {σ : Perm (Fin n)} :
    σ ∈ iteratedPermStepSet S le_rfl ↔ σ ∈ S ∪ S⁻¹ :=
  let rec aux : ∀ {k} {τ : PFin k}, IPSM S τ → k = n → ∃ σ', HEq τ σ' ∧ σ' ∈ S ∪ S⁻¹
    | _, _, .base_mem h, _ => ⟨_, HEq.rfl, .inl h⟩
    | _, _, .base_inv h, _ => ⟨_, HEq.rfl, .inr (by simpa using h)⟩
    | _, _, .step _ h₀, _ => absurd (le_ipsm h₀) (by omega)
  ⟨fun h ↦ let ⟨_, hh, hm⟩ := aux h rfl; eq_of_heq hh ▸ hm,
    fun h ↦ h.elim mem_iteratedPermStepSet_of_mem mem_iteratedPermStepSet_of_inv_mem⟩
theorem iteratedPermStepSet_self {n : ℕ} (S : Set (Perm (Fin n))) :
    iteratedPermStepSet S le_rfl = S ∪ S⁻¹ := Set.ext fun _ ↦ mem_iteratedPermStepSet_self S
theorem mem_iteratedPermStepSet_succ {n m : ℕ} (hnm : n ≤ m) (S : Set (Perm (Fin n)))
    {τ : Perm (Fin (m + 1))} : τ ∈ iteratedPermStepSet S (Nat.le_succ_of_le hnm) ↔
      ∃ (i : Fin (m + 2)) (μ : Perm (Fin m)),
        μ ∈ iteratedPermStepSet S hnm ∧ τ = permStep i μ :=
  let rec aux : ∀ {k} {ρ : PFin k}, IPSM S ρ → k = m + 1 →
      ∃ i μ, μ ∈ IPS S hnm ∧ HEq ρ (permStep i μ)
    | _, _, .base_mem _, h | _, _, .base_inv _, h => by omega
    | _, _, .step _ h₀, h => by obtain rfl := Nat.succ_inj.mp h; exact ⟨_, _, h₀, HEq.rfl⟩
  ⟨fun h ↦ let ⟨_, _, hμ, hh⟩ := aux h rfl; ⟨_, _, hμ, eq_of_heq hh⟩,
    fun ⟨i, _, hμ, hEq⟩ ↦ hEq ▸ permStep_mem_iteratedPermStepSet hμ i⟩
/-- The subgroup of `Equiv.Perm (Fin k)` generated by `iteratedPermStepSet S hnk`. -/
def iteratedPermStepSubgroup {n : ℕ} (S : Set (Perm (Fin n))) {k : ℕ} (hnk : n ≤ k) :
    Subgroup (Perm (Fin k)) := closure (iteratedPermStepSet S hnk)
private abbrev IPSG := @iteratedPermStepSubgroup
theorem iteratedPermStepSubgroup_def {n : ℕ} (S : Set (Perm (Fin n))) {k : ℕ} (hnk : n ≤ k) :
    iteratedPermStepSubgroup S hnk = Subgroup.closure (iteratedPermStepSet S hnk) := by rfl
theorem subset_iteratedPermStepSubgroup {n k : ℕ} (hnk : n ≤ k) (S : Set (Perm (Fin n))) :
    iteratedPermStepSet S hnk ⊆ (iteratedPermStepSubgroup S hnk : Set (Perm (Fin k))) :=
  subset_closure
theorem iteratedPermStepSubgroup_mono {n k : ℕ} (hnk : n ≤ k) {S T : Set (Perm (Fin n))}
    (hST : S ⊆ T) : iteratedPermStepSubgroup S hnk ≤ iteratedPermStepSubgroup T hnk :=
  closure_mono (iteratedPermStepSet_mono hnk hST)
theorem iteratedPermStepSubgroup_le_of_subset {n k : ℕ} {hnk : n ≤ k} {S : Set (Perm (Fin n))}
    {G : Subgroup (Perm (Fin k))} (hG : iteratedPermStepSet S hnk ⊆ (G : Set (Perm (Fin k)))) :
    iteratedPermStepSubgroup S hnk ≤ G := (closure_le G).mpr hG
section
variable {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A] [IsScalarTower F A A]
  [SMulCommClass F A A]
theorem satisfiesPermId_of_mem_iteratedPermStepSet {n k : ℕ} (hn : 0 < n) (hnk : n ≤ k)
    {S : Set (Perm (Fin n))} (hS : ∀ σ ∈ S, SatisfiesPermId F A hn σ) {τ : Perm (Fin k)}
    (hτ : τ ∈ iteratedPermStepSet S hnk) : SatisfiesPermId F A (hn.trans_le hnk) τ :=
  iteratedPermStepSet_induction (p := fun {_} hnk τ ↦ SatisfiesPermId F A (hn.trans_le hnk) τ)
    (fun _ h ↦ hS _ h) (fun _ h ↦ satisfiesPermId_inv hn (hS _ h))
    (fun hnm i _ _ ↦ satisfiesPermId_permStep (hn.trans_le hnm) i) hτ
theorem iteratedPermStepSubgroup_le_permSubgroup {n k : ℕ} (hn : 0 < n) (hnk : n ≤ k)
    {S : Set (Perm (Fin n))} (hS : ∀ σ ∈ S, SatisfiesPermId F A hn σ) :
    iteratedPermStepSubgroup S hnk ≤ permSubgroup F A (hn.trans_le hnk) :=
  iteratedPermStepSubgroup_le_of_subset fun _ hτ ↦
    (mem_permSubgroup_iff _).mpr (satisfiesPermId_of_mem_iteratedPermStepSet hn hnk hS hτ)
theorem satisfiesPermId_of_mem_iteratedPermStepSubgroup {n k : ℕ} (hn : 0 < n) (hnk : n ≤ k)
    {S : Set (Perm (Fin n))} (hS : ∀ σ ∈ S, SatisfiesPermId F A hn σ) {τ : Perm (Fin k)}
    (hτ : τ ∈ iteratedPermStepSubgroup S hnk) : SatisfiesPermId F A (hn.trans_le hnk) τ :=
  (mem_permSubgroup_iff _).mp (iteratedPermStepSubgroup_le_permSubgroup hn hnk hS hτ)
end
end IteratedPermStep

section ExtractMultilinearAndCosetSum
section
variable (F : Type*) [CommSemiring F] {k : ℕ} (hk : 0 < k)
/-- Extracts the degree-`k` multilinear part in `x_0, ..., x_{k-1}`. -/
noncomputable def extractMultilinear :
    NonUnitalFreeAlgebra F ℕ →ₗ[F] NonUnitalFreeAlgebra F (Fin k) where
  toFun f := ∑ τ : PFin k, f.coeff (fsMap Fin.val (permWord hk τ)) • permMonomial hk τ
  map_add' _ _ := by simp only [coeff_add, Finsupp.add_apply, add_smul, sum_add_distrib]
  map_smul' _ _ := by
    simp only [coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]; rfl
theorem extractMultilinear_apply (f : NonUnitalFreeAlgebra F ℕ) :
    extractMultilinear F hk f = ∑ τ : Perm (Fin k),
      f.coeff (FreeSemigroup.map Fin.val (permWord hk τ)) • permMonomial hk τ := by rfl
@[simp] theorem extractMultilinear_single_permWord (σ : Perm (Fin k)) (r : F) :
    extractMultilinear F hk (single (FreeSemigroup.map Fin.val (permWord hk σ)) r) =
      r • permMonomial hk σ := by
  have hinj : Function.Injective (fun τ : PFin k ↦ fsMap Fin.val (permWord hk τ)) := fun _ _ h ↦
    Equiv.ext fun i ↦ Fin.val_injective
      (congrFun (by simpa [permWord_def, map_ofFin, ofFin_inj] using h) i)
  classical rw [extractMultilinear_apply, sum_eq_single σ
    (fun _ _ h ↦ by simp [coeff_single, hinj.ne h.symm]) (by simp)]; simp [coeff_single]
theorem extractMultilinear_single_of_ne {w : FreeSemigroup ℕ}
    (hw : ∀ σ : Perm (Fin k), w ≠ FreeSemigroup.map Fin.val (permWord hk σ)) (r : F) :
    extractMultilinear F hk (single w r) = 0 := by
  classical rw [extractMultilinear_apply]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hw]
theorem extractMultilinear_rename_finVal (f : NonUnitalFreeAlgebra F (Fin k)) :
    extractMultilinear F hk (rename Fin.val f) =
      ∑ τ : Perm (Fin k), f.coeff (permWord hk τ) • permMonomial hk τ :=
  extractMultilinear_apply F hk _ |>.trans <| sum_congr rfl fun _ _ ↦ by
    rw [NonUnitalFreeAlgebra.coeff_rename_of_injective Fin.val_injective]
@[simp] theorem extractMultilinear_rename_finVal_of_mem {f : NonUnitalFreeAlgebra F (Fin k)}
    (hf : f ∈ multilinearSubmodule F k) : extractMultilinear F hk (rename Fin.val f) = f := by
  rw [extractMultilinear_rename_finVal]; exact ((mem_multilinearSubmodule_iff hk).mp hf).symm
/-- Sums coefficients of `permWord hk τ` over the coset `q : Equiv.Perm (Fin k) ⧸ G`. -/
noncomputable def cosetSum (G : Subgroup (Perm (Fin k))) (q : Perm (Fin k) ⧸ G) :
    NonUnitalFreeAlgebra F (Fin k) →ₗ[F] F where
  toFun f := by
    classical exact ∑ τ : PFin k, if (τ : PFin k ⧸ G) = q then f.coeff (permWord hk τ) else 0
  map_add' _ _ := by
    classical simpa only [coeff_add, Finsupp.add_apply, ← sum_add_distrib] using
      sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  map_smul' _ _ := by
    classical simpa only [coeff_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum] using sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
private lemma cosetSum_pm (G : Subgroup (PFin k)) (q : PFin k ⧸ G) (ρ : PFin k)
    [Decidable ((ρ : PFin k ⧸ G) = q)] :
    cosetSum F hk G q (permMonomial hk ρ) = if (ρ : PFin k ⧸ G) = q then 1 else 0 := by
  classical change (∑ τ : PFin k, _) = _; rw [sum_eq_single ρ (fun _ _ h ↦ by simp [h.symm])
    (by simp)]; split_ifs <;> simp [*]
theorem cosetSum_permMonomial_of_eq (G : Subgroup (Perm (Fin k))) {q : Perm (Fin k) ⧸ G}
    {ρ : Perm (Fin k)} (hq : (QuotientGroup.mk ρ : Perm (Fin k) ⧸ G) = q) :
    cosetSum F hk G q (permMonomial hk ρ) = 1 := by classical simp [cosetSum_pm, hq]
theorem cosetSum_permMonomial_of_ne (G : Subgroup (Perm (Fin k))) {q : Perm (Fin k) ⧸ G}
    {ρ : Perm (Fin k)} (hq : (QuotientGroup.mk ρ : Perm (Fin k) ⧸ G) ≠ q) :
    cosetSum F hk G q (permMonomial hk ρ) = 0 := by classical simp [cosetSum_pm, hq]
end
private noncomputable abbrev eML := @extractMultilinear
private noncomputable abbrev ppSpan (F : Type*) [CommRing F] {k : ℕ} (hk : 0 < k)
    (G : Subgroup (PFin k)) : Submodule F (NFA F (Fin k)) :=
  span F {rename (⇑ν) (permPoly F hk τ) | (ν : PFin k) (τ ∈ G)}
section
variable (F : Type*) [CommRing F] {k : ℕ} (hk : 0 < k)
@[simp] theorem cosetSum_rename_permPoly_eq_zero (G : Subgroup (Perm (Fin k)))
    (q : Perm (Fin k) ⧸ G) (ν : Perm (Fin k)) {τ : Perm (Fin k)} (hτ : τ ∈ G) :
    cosetSum F hk G q (rename (⇑ν) (permPoly F hk τ)) = 0 := by
  have hcos : ((ν * τ : PFin k) : PFin k ⧸ G) = ν :=
    QuotientGroup.eq.mpr (by simpa using G.inv_mem hτ)
  classical rw [permPoly_def, map_sub, rename_perm_permMonomial, rename_perm_permMonomial,
    mul_one, map_sub, cosetSum_pm, cosetSum_pm, hcos, sub_self]
theorem cosetSum_permPoly_one_of_not_mem (G : Subgroup (Perm (Fin k))) {μ : Perm (Fin k)}
    (hμ : μ ∉ G) :
    cosetSum F hk G (QuotientGroup.mk (1 : Perm (Fin k))) (permPoly F hk μ) = 1 := by
  have hne : (μ : PFin k ⧸ G) ≠ (1 : PFin k) :=
    fun h ↦ hμ (by simpa using G.inv_mem (QuotientGroup.eq.mp h))
  classical simp [permPoly_def, cosetSum_pm, hne]
private lemma cosetSum_eq_zero_of_mem_span (G : Subgroup (PFin k)) (q : PFin k ⧸ G)
    {f : NFA F (Fin k)} (hf : f ∈ ppSpan F hk G) : cosetSum F hk G q f = 0 := by
  induction hf using span_induction with
  | zero => simp | add _ _ _ _ i₁ i₂ => rw [map_add, i₁, i₂, add_zero]
  | smul _ _ _ ih => rw [map_smul, ih, smul_zero]
  | mem _ h => obtain ⟨ν, τ, hτ, rfl⟩ := h; exact cosetSum_rename_permPoly_eq_zero F hk G q ν hτ
end
theorem not_mem_span_rename_permPoly_of_not_mem (F : Type*) [CommRing F] [Nontrivial F]
    {k : ℕ} (hk : 0 < k) (G : Subgroup (Perm (Fin k))) {μ : Perm (Fin k)} (hμ : μ ∉ G) :
    permPoly F hk μ ∉ span F {rename (⇑ν) (permPoly F hk τ) | (ν : Perm (Fin k)) (τ ∈ G)} := by
  intro hm; refine one_ne_zero ((cosetSum_permPoly_one_of_not_mem F hk G hμ).symm.trans ?_)
  exact cosetSum_eq_zero_of_mem_span F hk G (QuotientGroup.mk 1) hm
end ExtractMultilinearAndCosetSum

section TIdealDecomposition
open scoped Pointwise
private abbrev OptFS (α : Type*) := Option (FS α)
section
variable {α β : Type*}
private lemma fs_len_pos (u : FS α) : 1 ≤ u.length := Nat.succ_pos _
private lemma card_le_sum_len {n : ℕ} (v : Fin n → FS α) : n ≤ ∑ i : Fin n, (v i).length := by
  simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ fs_len_pos (v i)
private lemma fsLiftOf (u : FS α) : lift fsOf u = u := by induction u using recOnMul <;> simp [*]
private lemma fs_lift_map {M : Type*} [Semigroup M] (g : β → M) (e : α → β) (u : FS α) :
    lift g (fsMap e u) = lift (g ∘ e) u := by induction u using recOnMul <;> simp [*]
private lemma lift_single1 {F : Type*} [CommSemiring F] (u : α → FS β) (w : FS α) :
    lift (fun i ↦ single (u i) (1 : F)) w = single (lift u w) 1 := by
  induction w using recOnMul <;> simp [*, single_mul_single]
private lemma toFM_map (e : α → β) (u : FS α) :
    toFreeMonoid (fsMap e u) = FreeMonoid.map e (toFreeMonoid u) := by
  induction u using recOnMul <;> simp [*]
private lemma toList_of_mul (y : α) (u : FS α) :
    (toFreeMonoid (fsOf y * u)).toList = y :: (toFreeMonoid u).toList := by
  simp [toFreeMonoid_of, toList_mul, toList_of]
private def oApp : OptFS α → FS α → OptFS α → FS α
  | none, w, none => w | some a, w, none => a * w
  | none, w, some b => w * b | some a, w, some b => a * w * b
private lemma fs_eq {u v : FS α} (h : (toFreeMonoid u).toList = (toFreeMonoid v).toList) :
    u = v := FreeSemigroup.toFreeMonoid_injective (FreeMonoid.ext h)
private lemma ex_map {e : α → β} {w : FS β}
    (hw : ∀ b ∈ (toFreeMonoid w).toList, ∃ a, e a = b) : ∃ u : FS α, fsMap e u = w := by
  induction w using recOnMul with
  | ih1 b => obtain ⟨a, ha⟩ := hw b (by simp [toFreeMonoid_of]); exact ⟨.of a, by simp [ha]⟩
  | ih2 _ _ _ ih =>
    rw [toList_of_mul] at hw; obtain ⟨a, ha⟩ := hw _ (mem_cons.mpr (.inl rfl))
    obtain ⟨u, hu⟩ := ih fun _ h ↦ hw _ (mem_cons.mpr (.inr h))
    exact ⟨.of a * u, by simp [ha, hu]⟩
private lemma peel_head (w₀ : FS α) (v₂ : OptFS α) :
    ∃ a v₀', ∀ M', oApp (some w₀) M' v₂ = fsOf a * oApp v₀' M' v₂ := by
  induction w₀ using recOnMul with
  | ih1 a => exact ⟨a, none, fun _ ↦ by cases v₂ <;> simp [oApp, mul_assoc]⟩
  | ih2 a w₀' => exact ⟨a, some w₀', fun _ ↦ by cases v₂ <;> simp [oApp, mul_assoc]⟩
private lemma peel_last (w₂ : FS α) :
    ∃ a v₂', ∀ M', oApp none M' (some w₂) = oApp none M' v₂' * fsOf a := by
  induction w₂ using recOnMul with
  | ih1 a => exact ⟨a, none, fun _ ↦ rfl⟩
  | ih2 b _ _ ih => obtain ⟨a, v₂', hv⟩ := ih; exact ⟨a, some (v₂'.elim (fsOf b) (fsOf b * ·)),
      fun M' ↦ by cases v₂' <;> simpa [oApp, mul_assoc] using hv (M' * fsOf b)⟩
private lemma len_lift {n : ℕ} (hn : 0 < n) (v : Fin n → FS α) (σ : PFin n) :
    (lift v (permWord hn σ)).length = ∑ i : Fin n, (v i).length := by
  let rec hgen : ∀ (m : ℕ) (hm : 0 < m) (g : Fin m → Fin n),
      (lift v (ofFin hm g)).length = ∑ i : Fin m, (v (g i)).length
    | 0, hm, _ => by omega | 1, _, _ => by simp
    | m + 2, _, g => by rw [lift_ofFin_succ v m.succ_pos, length_mul, hgen _ m.succ_pos]; exact
        (Fin.sum_univ_succ fun i ↦ (v (g i)).length).symm
  rw [permWord_def, hgen n hn σ]; exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl
private lemma len_oApp (u₀ : OptFS α) (w : FS α) (u₂ : OptFS α) :
    (oApp u₀ w u₂).length = u₀.elim 0 length + w.length + u₂.elim 0 length := by
  cases u₀ <;> cases u₂ <;> simp [oApp, length_mul]
private def splitW {n : ℕ} (j : Fin n) (a b : FS α) (v : Fin n → FS α) : Fin (n + 1) → FS α :=
  fun r ↦ if _ : r.1 < j.1 then v ⟨r.1, by omega⟩
    else if r.1 = j.1 then a else if r.1 = j.1 + 1 then b else v ⟨r.1 - 1, by omega⟩
end
private lemma count_pw {n : ℕ} (hn : 0 < n) (σ : PFin n) (j : Fin n) :
    (toFreeMonoid (permWord hn σ)).toList.count j = 1 := by
  rw [permWord_def, toFreeMonoid_ofFin, toList_ofList, (List.nodup_ofFn.mpr σ.injective).count]
  simp [mem_ofFn, show ∃ i, σ i = j from ⟨σ⁻¹ j, σ.apply_symm_apply j⟩]
private lemma lift_upd0 {X A : Type*} [NonUnitalRing A] [DecidableEq X] (j : X) (v : X → A)
    (x : A) (w : FS X) (hc : (toFreeMonoid w).toList.count j = 0) :
    lift (update v j x) w = lift v w := by
  induction w using recOnMul with
  | ih1 y => simp [show y ≠ j by rintro rfl; simp [toFreeMonoid_of] at hc]
  | ih2 y u _ ih => rw [toList_of_mul, count_cons, Nat.add_eq_zero_iff] at hc; rw [map_mul,
      map_mul, lift_of, lift_of, ih hc.1, update_of_ne (by rintro rfl; simp at hc)]
private lemma lift_upd_lin {X F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [DecidableEq X] (j : X) (v : X → A) (w : FS X)
    (hc : (toFreeMonoid w).toList.count j = 1) : lift (update v j 0) w = 0 ∧
      (∀ a b, lift (update v j (a + b)) w = lift (update v j a) w + lift (update v j b) w) ∧
      (∀ (c : F) a, lift (update v j (c • a)) w = c • lift (update v j a) w) := by
  induction w using recOnMul with
  | ih1 y => simp [show y = j by by_contra h; simp [toFreeMonoid_of, h] at hc]
  | ih2 y u _ ih =>
    rw [toList_of_mul, count_cons] at hc; rcases eq_or_ne y j with rfl | hy
    · simp only [beq_self_eq_true, ↓reduceIte] at hc
      simp [fun a ↦ lift_upd0 y v a u (by omega), add_mul, smul_mul_assoc]
    · simp only [beq_iff_eq, hy, ↓reduceIte, add_zero] at hc; obtain ⟨h0, h1, h2⟩ := ih hc
      simp [update_of_ne hy, h0, h1, h2, mul_add, mul_smul_comm]
private lemma single_smul1 {F α : Type*} [CommRing F] (w : α) (c : F) :
    (single w c : MonoidAlgebra F α) = c • single w 1 := by ext u; simp [coeff_single]
private noncomputable def ppGen (F : Type*) [CommRing F] {n : ℕ} (hn : 0 < n) (σ : PFin n)
    (u₀ u₂ : OptFS ℕ) (u : Fin n → FS ℕ) : NFA F ℕ :=
  single (oApp u₀ (lift u (permWord hn 1)) u₂) 1 -
    single (oApp u₀ (lift u (permWord hn σ)) u₂) 1
private noncomputable abbrev genM (F : Type*) [CommRing F] {n : ℕ} (hn : 0 < n)
    (S : Set (PFin n)) : Submodule F (NFA F ℕ) :=
  span F {g | ∃ σ ∈ S, ∃ u₀ u₂ u, g = ppGen F hn σ u₀ u₂ u}
section
variable (F : Type*) [CommRing F] {n : ℕ} (hn : 0 < n)
private lemma ppGen_nn (σ : PFin n) (u : Fin n → FS ℕ) :
    ppGen F hn σ none none u = eval (R := F) (fun i ↦ single (u i) 1) (permPoly F hn σ) := by
  rw [eval_permPoly, lift_single1, lift_single1, ppGen, oApp, oApp]
private lemma eval_mem_genSpan (S : Set (PFin n)) {σ} (hσ : σ ∈ S) : ∀ (r : ℕ) (_ : r ≤ n)
    (v : Fin n → NFA F ℕ) (_ : ∀ i : Fin n, r ≤ i.1 → ∃ w : FS ℕ, v i = single w 1),
    eval (R := F) v (permPoly F hn σ) ∈ genM F hn S
  | 0, _, v, hv => by
    choose u hu using fun i : Fin n ↦ hv i (Nat.zero_le _)
    rw [show v = _ from funext hu, ← ppGen_nn]; exact subset_span ⟨σ, hσ, none, none, u, rfl⟩
  | r + 1, hr, v, hv => by
    let j : Fin n := ⟨r, hr⟩; have h₁ := lift_upd_lin (F := F) j v _ (count_pw hn 1 j)
    have h₂ := lift_upd_lin (F := F) j v _ (count_pw hn σ j)
    suffices ∀ g, eval (R := F) (update v j g) (permPoly F hn σ) ∈ genM F hn S from
      Function.update_eq_self j v ▸ this (v j)
    intro g; induction g using induction_linear with
    | zero => simp [eval_permPoly, h₁.1, h₂.1]
    | add _ _ i₁ i₂ =>
      simpa [eval_permPoly, h₁.2.1, h₂.2.1, sub_add_sub_comm] using add_mem i₁ i₂
    | single w c =>
      rw [single_smul1, eval_permPoly, h₁.2.2 c _, h₂.2.2 c _, ← smul_sub,
        ← eval_permPoly (F := F)]
      refine Submodule.smul_mem _ c (eval_mem_genSpan S hσ r (Nat.le_of_succ_le hr)
        (update v j (single w 1)) fun i h ↦ ?_)
      rcases eq_or_ne i j with rfl | hij; · exact ⟨w, by simp⟩
      rw [update_of_ne hij]; exact hv i (Nat.lt_of_le_of_ne h fun e ↦ hij (Fin.ext e.symm))
private lemma mem_genSpan (S : Set (PFin n)) {h : NFA F ℕ}
    (hh : h ∈ nonUnitalTIdealSpan F (permPolyNat F hn '' S)) : h ∈ genM F hn S := by
  let M := genM F hn S
  have h1 (v : FS ℕ) {x} (hx : x ∈ M) : single v (1 : F) * x ∈ M ∧ x * single v 1 ∈ M := by
    induction hx using span_induction with
    | zero => simp
    | add _ _ _ _ i₁ i₂ => simp [mul_add, add_mul, add_mem i₁.1 i₂.1, add_mem i₁.2 i₂.2]
    | smul s _ _ ih => simp [mul_smul_comm, smul_mul_assoc, M.smul_mem s ih.1, M.smul_mem s ih.2]
    | mem _ hg =>
      obtain ⟨σ, hσ, u₀, u₂, u, rfl⟩ := hg
      exact ⟨(by cases u₀ <;> cases u₂ <;> simp [ppGen, oApp, mul_sub, single_mul_single,
          mul_assoc] : single v 1 * ppGen F hn σ u₀ u₂ u =
          ppGen F hn σ (some (u₀.elim v (v * ·))) u₂ u) ▸ subset_span ⟨σ, hσ, _, u₂, u, rfl⟩,
        (by cases u₀ <;> cases u₂ <;> simp [ppGen, oApp, sub_mul, single_mul_single,
          mul_assoc] : ppGen F hn σ u₀ u₂ u * single v 1 =
          ppGen F hn σ u₀ (some (u₂.elim v (· * v))) u) ▸ subset_span ⟨σ, hσ, u₀, _, u, rfl⟩⟩
  have hmul (c : NFA F ℕ) {x} (hx : x ∈ M) : c * x ∈ M ∧ x * c ∈ M := by
    induction c using induction_linear with
    | zero => simp
    | add _ _ i₁ i₂ => simp [add_mul, mul_add, add_mem i₁.1 i₂.1, add_mem i₁.2 i₂.2]
    | single v r => rw [single_smul1, smul_mul_assoc, mul_smul_comm]; exact
        ⟨M.smul_mem r (h1 v hx).1, M.smul_mem r (h1 v hx).2⟩
  have hhom (φ : NFA F ℕ →ₙₐ[F] NFA F ℕ) {x} (hx : x ∈ M) : φ x ∈ M := by
    induction hx using span_induction with
    | zero => simp | add _ _ _ _ i₁ i₂ => exact map_add φ _ _ ▸ add_mem i₁ i₂
    | smul c _ _ ih => exact map_smul φ c _ ▸ M.smul_mem c ih
    | mem _ hg =>
      obtain ⟨σ, hσ, u₀, u₂, u, rfl⟩ := hg
      have hc : φ (ppGen F hn σ none none u) ∈ M := by
        rw [ppGen_nn, ← NonUnitalAlgHom.comp_apply, comp_eval]
        exact eval_mem_genSpan F hn S hσ n le_rfl _ fun i hi ↦ absurd i.isLt (not_lt.mpr hi)
      rw [show ppGen F hn σ u₀ u₂ u = u₂.elim id (fun v y ↦ y * single v 1) (u₀.elim id
        (fun v y ↦ single v 1 * y) (ppGen F hn σ none none u)) by cases u₀ <;> cases u₂ <;>
        simp [ppGen, oApp, mul_sub, sub_mul, single_mul_single, mul_assoc]]
      cases u₀ <;> cases u₂ <;> simp only [Option.elim_none, Option.elim_some, id_eq, map_mul]
      exacts [hc, (hmul _ hc).2, (hmul _ hc).1, (hmul _ (hmul _ hc).1).2]
  induction hh using nonUnitalTIdealSpan_induction with
  | zero => exact M.zero_mem | add _ _ _ _ i₁ i₂ => exact add_mem i₁ i₂
  | neg _ _ ih => exact neg_mem ih | smul c _ _ ih => exact M.smul_mem c ih
  | mul_left a _ _ ih => exact (hmul a ih).1 | mul_right _ b _ ih => exact (hmul b ih).2
  | hom φ _ _ ih => exact hhom φ ih
  | mem _ hf =>
    obtain ⟨σ, hσ, rfl⟩ := hf; exact subset_span
      ⟨σ, hσ, none, none, fun i ↦ .of i.1, by rw [permPolyNat_def, ppGen_nn]; rfl⟩
end
private lemma ips_of_step {n k : ℕ} {hnk : n + 1 ≤ k} {σ : PFin n} {i : Fin (n + 2)} {ρ : PFin k}
    (hρ : ρ ∈ IPS {permStep i σ} hnk) : ρ ∈ IPS {σ} (Nat.le_trans (Nat.le_succ n) hnk) := by
  have hinv : ∃ i' : Fin (n + 2), (permStep i σ)⁻¹ = permStep i' σ⁻¹ := Fin.cases
    ⟨0, by simp [permStep_zero, mul_inv_rev, embedPermSucc_inv, mul_assoc]⟩ (Fin.lastCases
      ⟨Fin.last (n + 1), by simp [permStep_last, embedPermSucc_inv]⟩
      fun j ↦ ⟨(σ⁻¹ j).castSucc.succ, by simp [permStep_succ_castSucc, mul_inv_rev,
        embedPermSucc_inv, mul_assoc]⟩) i
  change IPSM {permStep i σ} ρ at hρ; change IPSM {σ} ρ; clear hnk; induction hρ with
  | base_mem h => cases h; exact .step i (.base_mem rfl) | step j _ ih => exact .step j ih
  | base_inv h => cases h; obtain ⟨i', hi'⟩ := hinv; exact hi' ▸ .step i' (.base_inv rfl)
private lemma pullback_oApp {α β : Type*} {n : ℕ} (hn : 0 < n) {e : α → β}
    (he : Function.Injective e) (u₀ u₂ : OptFS β) (u : Fin n → FS β) (τ : PFin n) (w : FS α)
    (hEq : oApp u₀ (lift u (permWord hn τ)) u₂ = fsMap e w) :
    ∃ (v₀ v₂ : OptFS α) (v : Fin n → FS α), (∀ ρ,
      oApp u₀ (lift u (permWord hn ρ)) u₂ = fsMap e (oApp v₀ (lift v (permWord hn ρ)) v₂)) ∧
      oApp v₀ (lift v (permWord hn τ)) v₂ = w := by
  have hg {z : FS (Fin n)} {i b} (hi : i ∈ (toFreeMonoid z).toList)
      (hb : b ∈ (toFreeMonoid (u i)).toList) : b ∈ (toFreeMonoid (lift u z)).toList := by
    induction z using recOnMul with | ih1 => simp_all [toFreeMonoid_of] | ih2 _ _ _ ih =>
      rw [toList_of_mul, mem_cons] at hi; rw [map_mul, map_mul, toList_mul, List.mem_append]
      exact hi.elim (fun h ↦ .inl (h ▸ hb)) (.inr ∘ ih)
  have hb {b} (h : b ∈ (toFreeMonoid (oApp u₀ (lift u (permWord hn τ)) u₂)).toList) :
      ∃ a, e a = b := by
    rw [hEq, toFM_map, toList_map, List.mem_map] at h; exact let ⟨a, _, ha⟩ := h; ⟨a, ha⟩
  choose v hv using fun i : Fin n ↦ ex_map (w := u i) fun _ h ↦ hb <| by
    have hi := hg (z := permWord hn τ) (by
      rw [permWord_def, toFreeMonoid_ofFin, toList_ofList, mem_ofFn]; exact ⟨τ⁻¹ i, by simp⟩) h
    cases u₀ <;> cases u₂ <;> simp [oApp, toList_mul, hi]
  have hopt (x : OptFS β) (hx : ∀ a ∈ x, ∀ b ∈ (toFreeMonoid a).toList,
      b ∈ (toFreeMonoid (oApp u₀ (lift u (permWord hn τ)) u₂)).toList) :
      ∃ y : OptFS α, Option.map (fsMap e) y = x := by cases x with
    | none => exact ⟨none, rfl⟩
    | some a =>
      obtain ⟨y, hy⟩ := ex_map (w := a) fun _ h ↦ hb (hx a rfl _ h); exact ⟨some y, by simp [hy]⟩
  obtain ⟨v₀, hv₀⟩ := hopt u₀ fun _ h _ h' ↦ by subst h; cases u₂ <;> simp [oApp, toList_mul, h']
  obtain ⟨v₂, hv₂⟩ := hopt u₂ fun _ h _ h' ↦ by subst h; cases u₀ <;> simp [oApp, toList_mul, h']
  have hml : ∀ z : FS (Fin n), fsMap e (lift v z) = lift (fsMap e ∘ v) z := fun z ↦ by
    induction z using recOnMul <;> simp [*]
  have hmap (ρ) :
      oApp u₀ (lift u (permWord hn ρ)) u₂ = fsMap e (oApp v₀ (lift v (permWord hn ρ)) v₂) := by
    have hfn : u = fsMap e ∘ v := funext fun i ↦ (hv i).symm
    cases v₀ <;> cases v₂ <;> simp [oApp, ← hv₀, ← hv₂, hfn, hml]
  refine ⟨v₀, v₂, v, hmap, fs_eq <| List.map_injective_iff.mpr he ?_⟩
  simpa [toFM_map, toList_map] using
    congrArg (FreeMonoid.toList ∘ toFreeMonoid) ((hmap τ).symm.trans hEq)
private lemma of0_mul_succ {m : ℕ} (hm : 0 < m) (ρ : PFin m) :
    fsOf 0 * fsMap Fin.succ (permWord hm ρ) = permWord m.succ_pos (permStep 0 ρ) := by
  rw [permWord_def, map_ofFin, permWord_def, FreeSemigroup.ofFin_succ hm,
    permStep_zero_apply_zero]; congr 2; exact funext fun k ↦ (permStep_zero_apply_succ ρ k).symm
private lemma castSucc_mul_last {m : ℕ} (hm : 0 < m) (ρ : PFin m) :
    fsMap castSucc (permWord hm ρ) * fsOf (Fin.last m) =
      permWord m.succ_pos (permStep (Fin.last (m + 1)) ρ) := fs_eq <| by
  rw [permWord_def, map_ofFin, permWord_def, map_mul, toFreeMonoid_of, toFreeMonoid_ofFin,
    toFreeMonoid_ofFin, toList_mul, toList_ofList, toList_ofList, toList_of, List.ofFn_succ',
    permStep_last_apply_last, List.concat_eq_append]; congr 2; ext; simp
private lemma of_mul_eq1 {m : ℕ} (hm : 0 < m) {a : Fin (m + 1)} {u : FS (Fin (m + 1))}
    (h : fsOf a * u = permWord m.succ_pos 1) : a = 0 ∧ u = fsMap Fin.succ (permWord hm 1) := by
  rw [← permStep_one 0, ← of0_mul_succ hm 1] at h; have hl := congrArg (FreeMonoid.toList ∘
    toFreeMonoid) h; simp only [comp_apply, map_mul, toFreeMonoid_of, toList_mul, toList_of,
      singleton_append, List.cons.injEq] at hl; exact ⟨hl.1, fs_eq hl.2⟩
private lemma mul_of_eq1 {m : ℕ} (hm : 0 < m) {u : FS (Fin (m + 1))} {a : Fin (m + 1)}
    (h : u * fsOf a = permWord m.succ_pos 1) :
    a = Fin.last m ∧ u = fsMap castSucc (permWord hm 1) := by
  rw [← permStep_one (Fin.last (m + 1)), ← castSucc_mul_last hm 1] at h
  have hl := congrArg (FreeMonoid.toList ∘ toFreeMonoid) h
  simp only [comp_apply, map_mul, toFreeMonoid_of, toList_mul, toList_of] at hl
  have hl₂ := List.singleton_inj.mp (List.append_inj_right' hl (by simp))
  exact ⟨hl₂, fs_eq (List.append_cancel_right (hl₂ ▸ hl))⟩
private lemma lift_v_step {n m : ℕ} (hn : 0 < n) (j : Fin n) (v : Fin n → FS (Fin m))
    {a b : FS (Fin m)} (hab : v j = a * b) (τ : PFin n) : lift v (permWord hn τ) =
      lift (splitW j a b v) (permWord n.succ_pos (permStep j.castSucc.succ τ)) := by
  let ev : NFA ℤ (Fin (n + 1)) →ₙₐ[ℤ] NFA ℤ (Fin m) :=
    eval fun r ↦ single (splitW j a b v r) 1
  have hf : (ev ∘ fun k : Fin n ↦ if k < j then of k.castSucc
      else if k = j then of j.castSucc * of j.succ else of k.succ) =
      fun k ↦ single (v k) 1 := funext fun k ↦ by
    rcases lt_trichotomy k j with h | rfl | h
    · simp [ev, h, splitW, Fin.lt_def.mp h]
    · simp [ev, splitW, hab, single_mul_single]
    · simp [ev, not_lt_of_gt h, ne_of_gt h, splitW,
        show ¬k.1 + 1 < j.1 ∧ k.1 + 1 ≠ j.1 ∧ k.1 ≠ j.1 by omega]
  have h := congrArg ev (polyStep_permMonomial ℤ hn j.castSucc.succ τ)
  rw [polyStep_succ_castSucc, ← NonUnitalAlgHom.comp_apply, comp_eval, hf, eval_permMonomial,
    eval_permMonomial, lift_single1, lift_single1] at h
  exact (MonoidAlgebra.single_left_inj (by decide : (1 : ℤ) ≠ 0)).mp h
private lemma ips_oApp_eq : ∀ (d : ℕ) {n m : ℕ} (hnm : m = n + d) (hn : 0 < n) (hm : 0 < m)
    (σ : PFin n) (v₀ v₂ : OptFS (Fin m)) (v : Fin n → FS (Fin m)),
    oApp v₀ (lift v (permWord hn 1)) v₂ = permWord hm 1 → ∃ ρ : PFin m,
      ρ ∈ IPS {σ} (by omega : n ≤ m) ∧ oApp v₀ (lift v (permWord hn σ)) v₂ = permWord hm ρ
  | 0, n, m, hnm, hn, hm, σ, v₀, v₂, v, hEq => by
    obtain rfl : m = n := hnm; have hlen := congrArg length hEq
    rw [len_oApp, len_lift hm v 1, permWord_def, length_ofFin] at hlen; have := card_le_sum_len v
    obtain ⟨rfl, rfl⟩ : v₀ = none ∧ v₂ = none :=
      ⟨by cases v₀ with | none => rfl | some w => have := fs_len_pos w; simp at hlen; omega,
       by cases v₂ with | none => rfl | some w => have := fs_len_pos w; simp at hlen; omega⟩
    have hveq : v = fsOf ∘ fun i ↦ (v i).head := funext fun i ↦ by
      have hl1 : (v i).length = 1 := ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        fun j _ ↦ fs_len_pos (v j)).mp (by simpa [oApp] using hlen.symm) i
        (Finset.mem_univ i)).symm
      cases hvi : v i; simp_all [length, FreeSemigroup.of]
    rw [oApp, hveq, ← fs_lift_map fsOf, fsLiftOf, permWord_def, map_ofFin, Perm.coe_one,
      comp_id, ofFin_inj] at hEq
    exact ⟨σ, IPSM.base_mem rfl, by rw [oApp, hveq, hEq, comp_id]; exact fsLiftOf _⟩
  | d + 1, n, m, hnm, hn, _hm, σ, some w₀, v₂, v, hEq => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨n + d, hnm⟩; have hm' : 0 < m' := by omega
    obtain ⟨a, v₀', hp⟩ := peel_head w₀ v₂; obtain ⟨rfl, hu⟩ := of_mul_eq1 hm' (hp _ ▸ hEq)
    obtain ⟨u₀', u₂', u, hmap, hsub⟩ := pullback_oApp hn (Fin.succ_injective _) v₀' v₂ v 1 _ hu
    obtain ⟨ρ', hρ', hρ'eq⟩ := ips_oApp_eq d (by omega) hn hm' σ u₀' u₂' u hsub
    exact ⟨permStep 0 ρ', IPSM.step 0 hρ', by rw [hp _, hmap σ, hρ'eq, of0_mul_succ hm' ρ']⟩
  | d + 1, n, m, hnm, hn, _hm, σ, none, some w₂, v, hEq => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨n + d, hnm⟩; have hm' : 0 < m' := by omega
    obtain ⟨a, v₂', hp⟩ := peel_last w₂; obtain ⟨rfl, hu⟩ := mul_of_eq1 hm' (hp _ ▸ hEq)
    obtain ⟨u₀', u₂', u, hmap, hsub⟩ :=
      pullback_oApp hn (Fin.castSucc_injective _) none v₂' v 1 _ hu
    obtain ⟨ρ', hρ', hρ'eq⟩ := ips_oApp_eq d (by omega) hn hm' σ u₀' u₂' u hsub
    exact ⟨permStep (Fin.last (m' + 1)) ρ', IPSM.step _ hρ',
      by rw [hp _, hmap σ, hρ'eq, castSucc_mul_last hm' ρ']⟩
  | d + 1, n, m, hnm, hn, _hm, σ, none, none, v, hEq => by
    have hlen := congrArg length hEq
    rw [oApp, len_lift hn v 1, permWord_def, length_ofFin] at hlen
    obtain ⟨j, a, b, hab⟩ : ∃ j : Fin n, ∃ a b : FS (Fin m), v j = a * b := by
      by_contra! hle
      have hs : ∀ i : Fin n, (v i).length = 1 := fun i ↦ by
        induction hv : v i using recOnMul with
        | ih1 => simp [FreeSemigroup.length_of] | ih2 a b _ _ => exact absurd hv (hle i (.of a) b)
      simp [hs] at hlen; omega
    obtain ⟨ρ, hρ, hρeq⟩ := ips_oApp_eq d (by omega) n.succ_pos _hm (permStep j.castSucc.succ σ)
      none none (splitW j a b v) (by rw [oApp, ← permStep_one j.castSucc.succ,
        ← lift_v_step hn j v hab 1]; simpa [oApp] using hEq)
    exact ⟨ρ, ips_of_step hρ, by rw [oApp, lift_v_step hn j v hab σ]; simpa [oApp] using hρeq⟩
private lemma ips_sub {n k : ℕ} {hnk : n ≤ k} {S : Set (PFin n)} {σ' : PFin n}
    (hσ' : σ' ∈ S ∪ S⁻¹) {ρ : PFin k} (hρ : ρ ∈ IPS {σ'} hnk) : ρ ∈ IPS S hnk := by
  change IPSM {σ'} ρ at hρ; change IPSM S ρ; clear hnk; induction hρ with
  | base_mem h => cases h; exact hσ'.elim .base_mem fun _ ↦ inv_inv σ' ▸ .base_inv (by simpa)
  | base_inv h => cases h; exact hσ'.elim .base_inv fun _ ↦ .base_mem (by simpa)
  | step j _ ih => exact .step j ih
private lemma em_ppGen_mem (F : Type*) [CommRing F] {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (S : Set (PFin n)) (σ : PFin n) (hσ : σ ∈ S) (u₀ u₂ : OptFS ℕ) (u : Fin n → FS ℕ) :
    (eML F hk (ppGen F hn σ u₀ u₂ u) = 0 ∧ k < n) ∨
      ∃ (hnk : n ≤ k), eML F hk (ppGen F hn σ u₀ u₂ u) ∈ ppSpan F hk (IPSG S hnk) := by
  let w₁ := oApp u₀ (lift u (permWord hn 1)) u₂; let w₂ := oApp u₀ (lift u (permWord hn σ)) u₂
  have hcase (σ' : PFin n) (hσ' : σ' ∈ S ∪ S⁻¹) (u' : Fin n → FS ℕ) (ν : PFin k)
      (hw₁ : oApp u₀ (lift u' (permWord hn 1)) u₂ = fsMap Fin.val (permWord hk ν)) :
      ∃ (hnk : n ≤ k), eML F hk (ppGen F hn σ' u₀ u₂ u') ∈ ppSpan F hk (IPSG S hnk) := by
    obtain ⟨v₀, v₂, v, hmap, heq_fin⟩ := pullback_oApp hn (Fin.val_injective.comp ν.injective)
      u₀ u₂ u' 1 (permWord hk 1)
      (by rw [hw₁, permWord_def, map_ofFin, permWord_def, map_ofFin]; rfl)
    have hnk : n ≤ k := by have hlen := congrArg length heq_fin; rw [len_oApp,
      permWord_def (hn := hk), length_ofFin, len_lift] at hlen; have := card_le_sum_len v; omega
    obtain ⟨ρ, hρ, hρeq⟩ := ips_oApp_eq (k - n) (by omega) hn hk σ' v₀ v₂ v heq_fin
    have hw₂' : oApp u₀ (lift u' (permWord hn σ')) u₂ = fsMap Fin.val (permWord hk (ν * ρ)) := by
      rw [hmap σ', hρeq, permWord_def, map_ofFin, permWord_def, map_ofFin]; rfl
    exact ⟨hnk, (by change eML F hk (single _ 1 - single _ 1) = _; simp only [map_sub, hw₁, hw₂',
        extractMultilinear_single_permWord, one_smul, permPoly_def, rename_perm_permMonomial,
        mul_one] : eML F hk (ppGen F hn σ' u₀ u₂ u') = rename (⇑ν) (permPoly F hk ρ)) ▸
      subset_span ⟨ν, ρ, subset_closure (ips_sub hσ' hρ), rfl⟩⟩
  by_cases h1 : ∃ ν : PFin k, w₁ = fsMap Fin.val (permWord hk ν)
  · obtain ⟨ν, hν⟩ := h1; exact .inr (hcase σ (.inl hσ) u ν hν)
  · by_cases h2 : ∃ μ : PFin k, w₂ = fsMap Fin.val (permWord hk μ)
    · obtain ⟨μ, hμ⟩ := h2; obtain ⟨hnk, hmem⟩ := hcase σ⁻¹ (.inr (by simpa using hσ)) (u ∘ σ) μ
        (by rw [← fs_lift_map, map_perm_permWord, mul_one]; exact hμ)
      rw [show ppGen F hn σ u₀ u₂ u = -ppGen F hn σ⁻¹ u₀ u₂ (u ∘ σ) from by
        simp only [ppGen, ← fs_lift_map, map_perm_permWord, mul_one, mul_inv_cancel, neg_sub],
        map_neg]; exact .inr ⟨hnk, neg_mem hmem⟩
    · push Not at h1 h2
      have h0 : eML F hk (ppGen F hn σ u₀ u₂ u) = 0 := by
        rw [ppGen, map_sub, extractMultilinear_single_of_ne F hk h1,
          extractMultilinear_single_of_ne F hk h2, sub_zero]
      by_cases hnk : n ≤ k; exacts [.inr ⟨hnk, h0 ▸ zero_mem _⟩, .inl ⟨h0, lt_of_not_ge hnk⟩]
theorem extractMultilinear_mem_span_of_mem_nonUnitalTIdealSpan (F : Type*) [CommRing F]
    {n k : ℕ} (hn : 0 < n) (hnk : n ≤ k) (S : Set (Perm (Fin n)))
    {h : NonUnitalFreeAlgebra F ℕ} (hh : h ∈ nonUnitalTIdealSpan F (permPolyNat F hn '' S)) :
    extractMultilinear F (hn.trans_le hnk) h ∈ span F
      {rename (⇑ν) (permPoly F (hn.trans_le hnk) τ) |
        (ν : Perm (Fin k)) (τ ∈ iteratedPermStepSubgroup S hnk)} := by
  let hk := hn.trans_le hnk; have hh' := mem_genSpan F hn S hh; clear hh
  induction hh' using span_induction with
  | zero => simp | add _ _ _ _ i₁ i₂ => rw [map_add]; exact add_mem i₁ i₂
  | smul c _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih
  | mem _ hg =>
    obtain ⟨σ, hσ, u₀, u₂, u, rfl⟩ := hg
    exact (em_ppGen_mem F hn hk S σ hσ u₀ u₂ u).elim
      (fun ⟨_, h⟩ ↦ absurd hnk (not_le_of_gt h)) fun ⟨_, h⟩ ↦ h
theorem cosetSum_extractMultilinear_eq_zero (F : Type*) [CommRing F] {n k : ℕ} (hn : 0 < n)
    (hnk : n ≤ k) (S : Set (Perm (Fin n))) (q : Perm (Fin k) ⧸ iteratedPermStepSubgroup S hnk)
    {h : NonUnitalFreeAlgebra F ℕ} (hh : h ∈ nonUnitalTIdealSpan F (permPolyNat F hn '' S)) :
    cosetSum F (hn.trans_le hnk) (iteratedPermStepSubgroup S hnk) q
      (extractMultilinear F (hn.trans_le hnk) h) = 0 :=
  cosetSum_eq_zero_of_mem_span F (hn.trans_le hnk) (IPSG S hnk) q
    (extractMultilinear_mem_span_of_mem_nonUnitalTIdealSpan F hn hnk S hh)
theorem mem_iteratedPermStepSubgroup_of_permPolyNat_mem (F : Type*) [CommRing F] [Nontrivial F]
    {n k : ℕ} (hn : 0 < n) (hnk : n ≤ k) (S : Set (Perm (Fin n))) {μ : Perm (Fin k)}
    (hμ : permPolyNat F (hn.trans_le hnk) μ ∈ nonUnitalTIdealSpan F (permPolyNat F hn '' S)) :
    μ ∈ iteratedPermStepSubgroup S hnk := by
  let hk := hn.trans_le hnk; by_contra hnot
  have hmem := extractMultilinear_mem_span_of_mem_nonUnitalTIdealSpan F hn hnk S hμ
  rw [permPolyNat_def, extractMultilinear_rename_finVal_of_mem F hk (permPoly_def (F := F) hk μ ▸
    sub_mem (permMonomial_mem_multilinearSubmodule hk 1)
      (permMonomial_mem_multilinearSubmodule hk μ))] at hmem
  exact not_mem_span_rename_permPoly_of_not_mem F hk (IPSG S hnk) hnot hmem
private lemma mem_psg_fq_iff (F : Type*) [CommRing F] [Nontrivial F] {n k : ℕ} (hn : 0 < n)
    (hnk : n ≤ k) (S : Set (PFin n)) (τ : PFin k) :
    τ ∈ permSubgroup F (FreeQuotient (nonUnitalTIdealSpan F (permPolyNat F hn '' S)))
      (hn.trans_le hnk) ↔ τ ∈ IPSG S hnk :=
  (mem_permSubgroup_iff _).trans <| (satisfiesPermId_freeQuotient_iff _ τ).trans
    ⟨mem_iteratedPermStepSubgroup_of_permPolyNat_mem F hn hnk S, fun h ↦
      (satisfiesPermId_freeQuotient_iff _ τ).mp ((mem_permSubgroup_iff _).mp
        (iteratedPermStepSubgroup_le_permSubgroup hn hnk (fun σ hσ ↦
          (satisfiesPermId_freeQuotient_iff hn σ).mpr
            (subset_nonUnitalTIdealSpan (S := permPolyNat F hn '' S) ⟨σ, hσ, rfl⟩)) h))⟩
theorem mem_nonUnitalTIdealSpan_permPolyNat_coset_invariant (F : Type*) [CommRing F]
    [Nontrivial F] {n k : ℕ} (hn : 0 < n) (hnk : n ≤ k) (S : Set (Perm (Fin n)))
    (ν μ : Perm (Fin k)) :
    rename Fin.val (permMonomial (R := F) (hn.trans_le hnk) ν -
        permMonomial (R := F) (hn.trans_le hnk) μ) ∈
        nonUnitalTIdealSpan F (permPolyNat F hn '' S) ↔
      ν⁻¹ * μ ∈ iteratedPermStepSubgroup S hnk := by
  rw [← satisfiesPoly_freeQuotient_fin_iff, ← isMonomialEquiv_iff,
    isMonomialEquiv_iff_inv_mul_mem, mem_psg_fq_iff F hn hnk S]
theorem permSubgroup_freeQuotient_permPolyNat_eq (F : Type*) [CommRing F] [Nontrivial F]
    {n k : ℕ} (hn : 0 < n) (hnk : n ≤ k) (S : Set (Perm (Fin n))) :
    permSubgroup F (FreeQuotient (nonUnitalTIdealSpan F (permPolyNat F hn '' S)))
      (hn.trans_le hnk) = iteratedPermStepSubgroup S hnk :=
  Subgroup.ext (mem_psg_fq_iff F hn hnk S)
/-- First part of `thm:Consequences` (`main.tex:240-257`). -/
theorem consequences_multilinear_eq {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] {n k : ℕ} (hn : 0 < n) (hnk : n < k)
    (hI : ordinaryTIdeal_toNonUnitalTIdeal F A ℕ = nonUnitalTIdealSpan F
      (permPolyNat F hn '' (permSubgroup F A hn : Set (Perm (Fin n))))) :
    ordinaryTIdeal F A (Fin k) ⊓ multilinearSubmodule F k = span F
      {rename (⇑ν) (permPoly F (hn.trans hnk) τ) |
        (ν : Perm (Fin k)) (τ ∈ permSubgroup F A (hn.trans hnk))} := by
  let hk : 0 < k := hn.trans hnk; refine le_antisymm ?_ (span_le.mpr ?_)
  · intro f ⟨hfI, hfml⟩
    have hspan := extractMultilinear_mem_span_of_mem_nonUnitalTIdealSpan F hn hnk.le _
      (hI ▸ mem_ordinaryTIdeal_toNonUnitalTIdeal_iff.mpr
        ((mem_ordinaryTIdeal_iff.mp hfI).rename Fin.val))
    rw [extractMultilinear_rename_finVal_of_mem F hk hfml] at hspan; refine span_mono ?_ hspan
    rintro _ ⟨ν, τ, hτ, rfl⟩; exact ⟨ν, τ, iteratedPermStepSubgroup_le_permSubgroup hn hnk.le
      (fun _ hσ ↦ (mem_permSubgroup_iff hn).mp hσ) hτ, rfl⟩
  · rintro _ ⟨ν, τ, hτ, rfl⟩
    refine ⟨ordinaryTIdeal_comp_nonUnitalAlgHom _ (mem_ordinaryTIdeal_iff.mpr
      ((satisfiesPermId_iff hk τ).mp ((mem_permSubgroup_iff hk).mp hτ))), ?_⟩
    rw [permPoly_def, map_sub, rename_perm_permMonomial, rename_perm_permMonomial, mul_one]
    exact sub_mem (permMonomial_mem_multilinearSubmodule hk ν)
      (permMonomial_mem_multilinearSubmodule hk (ν * τ))
/-- Second part of `thm:Consequences` (`main.tex:241`, with subgroup closure repair). -/
theorem consequences_permSubgroup_eq {F A : Type*} [CommRing F] [Nontrivial F] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] {n k : ℕ} (hn : 0 < n) (hnk : n < k)
    (hI : ordinaryTIdeal_toNonUnitalTIdeal F A ℕ = nonUnitalTIdealSpan F
      (permPolyNat F hn '' (permSubgroup F A hn : Set (Perm (Fin n))))) :
    permSubgroup F A (hn.trans hnk) =
      iteratedPermStepSubgroup (permSubgroup F A hn : Set (Perm (Fin n))) hnk.le :=
  le_antisymm (fun _ hτ ↦ mem_iteratedPermStepSubgroup_of_permPolyNat_mem F hn hnk.le _
      (hI ▸ mem_ordinaryTIdeal_toNonUnitalTIdeal_iff.mpr
        ((satisfiesPermId_iff_nat _ _).mp ((mem_permSubgroup_iff _).mp hτ))))
    (iteratedPermStepSubgroup_le_permSubgroup hn hnk.le
      fun _ hσ ↦ (mem_permSubgroup_iff hn).mp hσ)
end TIdealDecomposition

/-! ### 2. Latyshev's theorem (`thm:Latyshev`) and `MulOpposite` duality -/

section Latyshev
open MulOpposite (op unop op_mul op_injective)
private abbrev revP (n : ℕ) : PFin n := Fin.revPerm
private abbrev opRev {A : Type*} {n : ℕ} (v : Fin n → A) : Fin n → Aᵐᵒᵖ := op ∘ v ∘ ⇑(revP n)
private lemma viaEmb0 {n : ℕ} (e : Fin 0 ↪ Fin n) (τ : PFin 0) : viaEmbedding τ e = 1 :=
  Perm.ext fun _ ↦ viaEmbedding_apply_of_notMem _ _ _ (by rintro ⟨j, _⟩; exact Fin.elim0 j)
private lemma revP_conj0 {n : ℕ} (hn : 0 < n) {σ : PFin n}
    (hσlast : σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    (revP n * σ * revP n) ⟨0, hn⟩ ≠ ⟨0, hn⟩ := fun h ↦ hσlast <| by
  rw [show (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) = revP n ⟨0, hn⟩ from Fin.ext
    (by simp [revP])]; simpa [Perm.mul_apply, revP] using congrArg (revP n) h
private lemma append_eq {A : Type*} {m n : ℕ} (v : Fin (m + n) → A) :
    v = Fin.append (v ∘ castAdd n) (v ∘ natAdd m) := funext (Fin.addCases (by simp) (by simp))
section
variable {A : Type*} [NonUnitalRing A]
private lemma lift_upd_pw {n : ℕ} (hn : 0 < n) (σ : PFin n) (x : Fin n → A) (z : A) :
    lift (update x (σ ⟨0, hn⟩) (z * x (σ ⟨0, hn⟩))) (permWord hn σ) =
      z * lift x (permWord hn σ) := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨_ | m', rfl⟩
  · obtain rfl : σ = 1 := Subsingleton.elim _ _; simp [permWord_def]
  · rw [show (⟨0, hn⟩ : Fin _) = 0 from rfl, permWord_def, lift_ofFin_succ _ m'.succ_pos,
      lift_ofFin_succ _ m'.succ_pos, update_self, mul_assoc, lift_upd0 (σ 0) x _ _
        (by rw [toFreeMonoid_ofFin, toList_ofList, List.count_ofFn]; simp [Fin.succ_ne_zero])]
private lemma lift_ofFin_c {α : Type*} {m : ℕ} (hm : 0 < m) (v : α → A) (f : Fin m → α) :
    lift v (ofFin hm f) = lift (v ∘ f) (permWord hm 1) := by
  rw [permWord_def, Perm.coe_one, ← fs_lift_map, map_ofFin]; rfl
private lemma lift_foldr : ∀ {k : ℕ} (hk : 0 < k) (y : Fin k → A) (P : A),
    lift y (permWord hk 1) * P = (List.ofFn y).foldr (· * ·) P
  | 0, hk, _, _ => by omega | 1, _, y, P => by simp [permWord_def, FreeSemigroup.ofFin_one]
  | k + 2, _, y, P => by rw [permWord_def, lift_ofFin_succ y k.succ_pos, mul_assoc, Perm.coe_one,
      Function.id_comp, lift_ofFin_c, lift_foldr k.succ_pos]; simp [List.ofFn_succ]
private lemma lift_append1 {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x : Fin m → A) (y : Fin n → A) :
    lift (Fin.append x y) (permWord (Nat.add_pos_left hm n) 1) =
      lift x (permWord hm 1) * lift y (permWord hn 1) := by
  rw [permWord_def, show ofFin (Nat.add_pos_left hm n) ⇑(1 : PFin (m + n)) = ofFin hm
      (castAdd n : Fin m → Fin (m + n)) * ofFin hn (natAdd m) from by
    rw [FreeSemigroup.ofFin_mul_ofFin]; congr 1
    exact funext (Fin.addCases (fun _ ↦ by simp) fun _ ↦ by simp), map_mul, lift_ofFin_c,
    lift_ofFin_c, show Fin.append x y ∘ castAdd n = x from funext (Fin.append_left x y),
    show Fin.append x y ∘ natAdd m = y from funext (Fin.append_right x y)]
private lemma op_lift_id : ∀ {n : ℕ} (hn : 0 < n) (f : Fin n → A),
    lift (opRev f) (permWord hn 1) = op (lift f (permWord hn 1))
  | 0, hn, _ => by omega | 1, _, f => by simp [opRev, revP, permWord_def]
  | m + 2, _, f => by
    conv_lhs => rw [permWord_def, lift_ofFin_succ _ m.succ_pos, Perm.one_apply, Perm.coe_one,
      Function.id_comp, lift_ofFin_c, show opRev f 0 = op (f (Fin.last _)) from by
        simp [opRev, revP], show opRev f ∘ Fin.succ = opRev (f ∘ castSucc) from by
        ext; simp [opRev, revP, Fin.rev_succ], op_lift_id m.succ_pos, ← op_mul]
    conv_rhs => rw [show permWord (m + 1).succ_pos (1 : PFin (m + 2)) =
      fsMap castSucc (permWord m.succ_pos 1) * fsOf (Fin.last (m + 1)) from by
        simpa [permStep_one] using (castSucc_mul_last m.succ_pos 1).symm, map_mul, lift_of,
      fs_lift_map]; rfl
private lemma op_lift_pw {n : ℕ} (hn : 0 < n) (v : Fin n → A) (σ : PFin n) :
    lift (opRev v) (permWord hn (revP n * σ * revP n)) = op (lift v (permWord hn σ)) := by
  have hc : opRev v ∘ ⇑(revP n * σ * revP n) = opRev (v ∘ σ) := by ext; simp [opRev, revP]
  conv_lhs => rw [permWord_def, lift_ofFin_c, hc, op_lift_id hn]
  conv_rhs => rw [permWord_def, lift_ofFin_c]
end
section
variable {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A] [IsScalarTower F A A]
  [SMulCommClass F A A]
/-- Identity `eq:Latyshev` (`main.tex:278-281`) at the evaluation level. -/
theorem latyshev_left_insert_poly {n : ℕ} {hn : 0 < n} {σ : Perm (Fin n)}
    (_hσ0 : σ ⟨0, hn⟩ ≠ ⟨0, hn⟩) (z : A) (x : Fin n → A) :
    z * eval (R := F) x (permPoly F hn σ) -
        eval (R := F) (update x (σ ⟨0, hn⟩) (z * x (σ ⟨0, hn⟩))) (permPoly F hn σ) =
      z * lift x (permWord hn 1) -
        lift (update x (σ ⟨0, hn⟩) (z * x (σ ⟨0, hn⟩))) (permWord hn 1) := by
  rw [eval_permPoly, eval_permPoly, mul_sub, lift_upd_pw hn σ x z]; abel
/-- Equation `eq:Latyshev` (`main.tex:278-281`). -/
theorem latyshev_left_insert {n : ℕ} {hn : 0 < n} {σ : Perm (Fin n)}
    (hσ : SatisfiesPermId F A hn σ) (hσ0 : σ ⟨0, hn⟩ ≠ ⟨0, hn⟩) (z : A) (x : Fin n → A) :
    z * lift x (permWord hn 1) =
      lift (update x (σ ⟨0, hn⟩) (z * x (σ ⟨0, hn⟩))) (permWord hn 1) := by
  have heq := latyshev_left_insert_poly (F := F) hσ0 z x; rw [(satisfiesPermId_iff hn σ).mp hσ x,
    (satisfiesPermId_iff hn σ).mp hσ _, mul_zero, sub_zero] at heq; exact sub_eq_zero.mp heq.symm
/-- Equation `eq:y1y2` (`main.tex:292-293`). -/
theorem latyshev_left_swap {n : ℕ} {hn : 0 < n} {σ : Perm (Fin n)}
    (hσ : SatisfiesPermId F A hn σ) (hσ0 : σ ⟨0, hn⟩ ≠ ⟨0, hn⟩) (y₁ y₂ : A) (x : Fin n → A) :
    y₁ * y₂ * lift x (permWord hn 1) = y₂ * y₁ * lift x (permWord hn 1) := by
  have hh (u : Fin n → A) (a : A) : a * lift u (permWord hn 1) =
      lift (update u ⟨0, hn⟩ (a * u ⟨0, hn⟩)) (permWord hn 1) := by
    simpa using (lift_upd_pw hn 1 u a).symm
  have s1 := latyshev_left_insert hσ hσ0 y₁ (update x ⟨0, hn⟩ (y₂ * x ⟨0, hn⟩))
  have s2 := latyshev_left_insert hσ hσ0 y₂ (update x (σ ⟨0, hn⟩) (y₁ * x (σ ⟨0, hn⟩)))
  rw [← hh x y₂, update_of_ne hσ0] at s1
  rw [hh, update_of_ne hσ0.symm, Function.update_comm hσ0, ← s1, ← mul_assoc] at s2
  simp only [update_self, Function.update_idem, ← mul_assoc] at s2
  exact s2.trans (latyshev_left_insert hσ hσ0 (y₂ * y₁) x).symm
theorem latyshev_left_perm_mul {n k : ℕ} {hn : 0 < n} (hk : 0 < k) {σ : Perm (Fin n)}
    (hσ : SatisfiesPermId F A hn σ) (hσ0 : σ ⟨0, hn⟩ ≠ ⟨0, hn⟩) (τ : Perm (Fin k))
    (y : Fin k → A) (x : Fin n → A) : lift (y ∘ τ) (permWord hk 1) * lift x (permWord hn 1) =
      lift y (permWord hk 1) * lift x (permWord hn 1) := by
  classical
  have hp : (List.ofFn (y ∘ τ)).Perm (List.ofFn y) := List.perm_iff_count.mpr fun _ ↦ by
    simp only [List.count_ofFn]; exact Finset.card_bij (fun i _ ↦ τ i) (fun _ h ↦ by simpa using h)
      (fun _ _ _ _ h ↦ τ.injective h) (fun j hj ↦ ⟨τ⁻¹ j, by simpa using hj, τ.apply_symm_apply j⟩)
  let rec hex : ∀ (l : List A) (x : Fin n → A),
      ∃ x' : Fin n → A, l.foldr (· * ·) (lift x (permWord hn 1)) = lift x' (permWord hn 1)
    | [], x => ⟨x, rfl⟩ | a :: l, x => let ⟨x', hx'⟩ := hex l x; ⟨_, by
        simpa [hx'] using (lift_upd_pw hn 1 x' a).symm⟩
  let rec hperm : ∀ {l₁ l₂ : List A}, l₁.Perm l₂ → ∀ x : Fin n → A,
      l₁.foldr (· * ·) (lift x (permWord hn 1)) = l₂.foldr (· * ·) (lift x (permWord hn 1))
    | _, _, .nil, _ => rfl | _, _, .cons _ h, x => by simp [hperm h x]
    | _, _, .trans h₁ h₂, x => (hperm h₁ x).trans (hperm h₂ x)
    | _, _, .swap a b l, x => by
      obtain ⟨x', hx'⟩ := hex l x; simp only [List.foldr_cons, hx', ← mul_assoc]
      exact latyshev_left_swap hσ hσ0 b a x'
  rw [lift_foldr hk, lift_foldr hk]; exact hperm hp x
/-- Latyshev's theorem (`thm:Latyshev`, `main.tex:270-298`). -/
theorem latyshev_left_satisfiesPermId {n : ℕ} {hn : 0 < n} {σ : Perm (Fin n)}
    (hσ : SatisfiesPermId F A hn σ) (hσ0 : σ ⟨0, hn⟩ ≠ ⟨0, hn⟩) (k : ℕ) (τ : Perm (Fin k)) :
    SatisfiesPermId F A (Nat.add_pos_right k hn) (viaEmbedding τ (castAddEmb n)) := by
  rcases k with _ | k; · rw [viaEmb0]; exact satisfiesPermId_one _
  rw [satisfiesPermId_iff_eval_eq]; intro v; let y := v ∘ castAdd n; let x := v ∘ natAdd (k + 1)
  have hvτ : v ∘ ⇑(viaEmbedding τ (castAddEmb n)) = Fin.append (y ∘ τ) x := funext fun z ↦
    z.addCases
      (fun i ↦ by
        rw [comp_apply, Fin.append_left, ← Fin.castAddEmb_apply, viaEmbedding_apply]; rfl)
      (fun j ↦ by
        rw [comp_apply, viaEmbedding_apply_of_notMem _ _ _
          fun ⟨_, hj⟩ ↦ by have := congrArg Fin.val hj; simp at this; omega]
        simp [x])
  conv_rhs => rw [permWord_def, lift_ofFin_c, hvτ, lift_append1 k.succ_pos hn]
  rw [append_eq v, lift_append1 k.succ_pos hn, latyshev_left_perm_mul k.succ_pos hσ hσ0 τ y x]
theorem latyshev_left_permSubgroup {n : ℕ} {hn : 0 < n} {σ : Perm (Fin n)}
    (hσ : SatisfiesPermId F A hn σ) (hσ0 : σ ⟨0, hn⟩ ≠ ⟨0, hn⟩) (k : ℕ) (τ : Perm (Fin k)) :
    viaEmbedding τ (castAddEmb n) ∈ permSubgroup F A (Nat.add_pos_right k hn) :=
  (mem_permSubgroup_iff _).mpr (latyshev_left_satisfiesPermId hσ hσ0 k τ)
/-- `MulOpposite` duality (`main.tex:299-301`). -/
theorem satisfiesPermId_op_iff {n : ℕ} (hn : 0 < n) (σ : Perm (Fin n)) :
    SatisfiesPermId F Aᵐᵒᵖ hn (Fin.revPerm * σ * Fin.revPerm) ↔ SatisfiesPermId F A hn σ := by
  rw [satisfiesPermId_iff_eval_eq, satisfiesPermId_iff_eval_eq]
  refine ⟨fun h v ↦ op_injective ?_, fun h w ↦ ?_⟩
  · rw [← op_lift_id hn v, ← op_lift_pw hn v σ]; exact h (opRev v)
  · let v : Fin n → A := unop ∘ w ∘ ⇑(revP n)
    rw [← show opRev v = w from by ext; simp [opRev, v, revP], op_lift_id hn v, op_lift_pw, h v]
/-- Right-handed insertion equation `eq:Latyshev'` (`main.tex:304-305`). -/
theorem latyshev_right_insert {n : ℕ} {hn : 0 < n} {σ : Perm (Fin n)}
    (hσ : SatisfiesPermId F A hn σ)
    (hσlast : σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
    (z : A) (x : Fin n → A) :
    lift x (permWord hn 1) * z = lift (update x (σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
      (x (σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) * z)) (permWord hn 1) := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hL := latyshev_left_insert ((satisfiesPermId_op_iff hn σ).mpr hσ)
    (revP_conj0 hn hσlast) (op z) (opRev x)
  have hu : opRev (update x (σ last) (x (σ last) * z)) =
      update (opRev x) (revP n (σ last)) (op (x (σ last) * z)) := funext fun j ↦ by
    rcases eq_or_ne j (revP n (σ last)) with rfl | h; · simp [opRev, revP]
    dsimp [opRev]; rw [update_of_ne h,
      update_of_ne fun e ↦ h (by simpa [revP] using congrArg Fin.rev e)]; rfl
  rw [show (revP n * σ * revP n) ⟨0, hn⟩ = revP n (σ last) from by
      simp [revP, show revP n ⟨0, hn⟩ = last from Fin.ext (by simp [revP, last])],
    show opRev x (revP n (σ last)) = op (x (σ last)) from by simp [opRev, revP],
    ← op_mul, ← hu, op_lift_id hn, op_lift_id hn, ← op_mul] at hL; exact op_injective hL
/-- Right-handed swap equation `eq:y1y2'` (`main.tex:306-307`). -/
theorem latyshev_right_swap {n : ℕ} {hn : 0 < n} {σ : Perm (Fin n)}
    (hσ : SatisfiesPermId F A hn σ)
    (hσlast : σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
    (y₁ y₂ : A) (x : Fin n → A) :
    lift x (permWord hn 1) * (y₁ * y₂) = lift x (permWord hn 1) * (y₂ * y₁) := by
  have hL := latyshev_left_swap ((satisfiesPermId_op_iff hn σ).mpr hσ)
    (revP_conj0 hn hσlast) (op y₂) (op y₁) (opRev x)
  rw [op_lift_id hn x, ← op_mul, ← op_mul] at hL; exact op_injective hL
theorem latyshev_right_perm_mul {n k : ℕ} {hn : 0 < n} (hk : 0 < k) {σ : Perm (Fin n)}
    (hσ : SatisfiesPermId F A hn σ)
    (hσlast : σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
    (τ : Perm (Fin k)) (x : Fin n → A) (y : Fin k → A) :
    lift x (permWord hn 1) * lift (y ∘ τ) (permWord hk 1) =
      lift x (permWord hn 1) * lift y (permWord hk 1) := by
  have hL := latyshev_left_perm_mul hk ((satisfiesPermId_op_iff hn σ).mpr hσ)
    (revP_conj0 hn hσlast) (revP k * τ * revP k) (opRev y) (opRev x)
  rw [show opRev y ∘ ⇑(revP k * τ * revP k) = opRev (y ∘ τ) from by ext; simp [opRev, revP],
    op_lift_id hn x, op_lift_id hk y, op_lift_id hk (y ∘ τ), ← op_mul, ← op_mul] at hL
  exact op_injective hL
/-- Right-handed Latyshev theorem (`main.tex:299-308`). -/
theorem latyshev_right_satisfiesPermId {n : ℕ} {hn : 0 < n} {σ : Perm (Fin n)}
    (hσ : SatisfiesPermId F A hn σ)
    (hσlast : σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
    (k : ℕ) (τ : Perm (Fin k)) :
    SatisfiesPermId F A (Nat.add_pos_left hn k) (viaEmbedding τ (natAddEmb n)) := by
  rcases k with _ | k; · rw [viaEmb0]; exact satisfiesPermId_one _
  rw [satisfiesPermId_iff_eval_eq]; intro v; let x := v ∘ castAdd (k + 1); let y := v ∘ natAdd n
  have hvτ : v ∘ ⇑(viaEmbedding τ (natAddEmb n)) = Fin.append x (y ∘ τ) := funext <|
    Fin.addCases (fun _ ↦ by rw [comp_apply, viaEmbedding_apply_of_notMem _ _ _ fun ⟨_, hj⟩ ↦
        by have := congrArg Fin.val hj; simp at this; omega]; simp [x])
      fun _ ↦ by rw [comp_apply, Fin.append_right, ← Fin.natAddEmb_apply, viaEmbedding_apply]; rfl
  conv_rhs => rw [permWord_def, lift_ofFin_c, hvτ, lift_append1 hn k.succ_pos]
  rw [append_eq v, lift_append1 hn k.succ_pos, latyshev_right_perm_mul k.succ_pos hσ hσlast τ x y]
theorem latyshev_right_permSubgroup {n : ℕ} {hn : 0 < n} {σ : Perm (Fin n)}
    (hσ : SatisfiesPermId F A hn σ)
    (hσlast : σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
    (k : ℕ) (τ : Perm (Fin k)) :
    viaEmbedding τ (natAddEmb n) ∈ permSubgroup F A (Nat.add_pos_left hn k) :=
  (mem_permSubgroup_iff _).mpr (latyshev_right_satisfiesPermId hσ hσlast k τ)
end
end Latyshev

/-! ### 3. Commutator nilpotency and semiprimality (`main.tex:104-107`) -/
section CommutatorNilpotency
open TwoSidedIdeal (commutator mem_bot commutator_le_iff commutator_eq_bot_iff_mul_comm
  mul_sub_mul_mem_commutator mul_induction_on mul_le mul_mem_mul mul_le_left mem_top mul_le_mul
  mem_leftMulResiduation mem_rightMulResiduation)
open Quantale (leftMulResiduation_le_iff_mul_le rightMulResiduation_le_iff_mul_le)
section
variable {R : Type*} [NonUnitalRing R]
/-- Positive-exponent ideal power `I^[m]` for a two-sided ideal `I`. -/
def idealPow (I : TwoSidedIdeal R) : ℕ → TwoSidedIdeal R
  | 0 => ⊤ | 1 => I | n + 2 => idealPow I (n + 1) * I
@[simp] theorem idealPow_zero (I : TwoSidedIdeal R) : idealPow I 0 = ⊤ := by rfl
@[simp] theorem idealPow_one (I : TwoSidedIdeal R) : idealPow I 1 = I := by rfl
theorem idealPow_succ_pos (I : TwoSidedIdeal R) {n : ℕ} (hn : 0 < n) :
    idealPow I (n + 1) = idealPow I n * I := by cases n <;> [omega; rfl]
theorem idealPow_add (I : TwoSidedIdeal R) :
    ∀ {a b : ℕ}, 0 < a → 0 < b → idealPow I (a + b) = idealPow I a * idealPow I b
  | _, 0, _, hb => by omega | _, 1, ha, _ => idealPow_succ_pos I ha
  | a, b + 2, ha, _ => by rw [show a + (b + 2) = a + (b + 1) + 1 from by omega,
      idealPow_succ_pos I (by omega), idealPow_add I ha b.succ_pos,
      idealPow_succ_pos I b.succ_pos, TwoSidedIdeal.mul_assoc]
theorem idealPow_mono {I J : TwoSidedIdeal R} (h : I ≤ J) : ∀ n : ℕ, idealPow I n ≤ idealPow J n
  | 0 => le_rfl | 1 => h | n + 2 => mul_le_mul (idealPow_mono h (n + 1)) h
end
theorem idealPow_eq_pow {R : Type*} [Ring R] (I : TwoSidedIdeal R) : ∀ n : ℕ, idealPow I n = I ^ n
  | 0 => TwoSidedIdeal.one_eq_top.symm | 1 => (pow_one I).symm
  | n + 2 => by rw [idealPow_succ_pos I n.succ_pos, pow_succ, idealPow_eq_pow I (n + 1)]
section
variable {A : Type*} [NonUnitalRing A]
private lemma comm_le_top : ∀ m : ℕ, 0 < m →
    idealPow (commutator A) m ≤ idealPow (⊤ : TwoSidedIdeal A) (2 * m)
  | 0, hm => by omega | 1, _ => commutator_le_iff.mpr fun _ _ ↦ TwoSidedIdeal.sub_mem _
      (mul_mem_mul (mem_top _) (mem_top _)) (mul_mem_mul (mem_top _) (mem_top _))
  | m + 2, _ => by
    rw [idealPow_succ_pos _ m.succ_pos, show 2 * (m + 2) = 2 * (m + 1) + 2 from by omega,
      idealPow_add _ (by omega) (by omega)]
    exact mul_le_mul (comm_le_top (m + 1) m.succ_pos) (comm_le_top 1 zero_lt_one)
private lemma prepend_mul_pw {s : ℕ} (hs : 0 < s) (a : A) (u : Fin s → A) (σ : PFin s) :
    a * lift u (permWord hs σ) =
      lift (Fin.cases a u) (permWord s.succ_pos (viaEmbedding σ (succEmb s))) := by
  rw [permWord_def, lift_ofFin_c]; symm; rw [permWord_def, lift_ofFin_succ _ hs,
    viaEmbedding_apply_of_notMem _ _ _ (by rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj),
    Fin.cases_zero, lift_ofFin_c]; refine congrArg (fun f ↦ a * lift f _) (funext fun k ↦ ?_)
  change Fin.cases a u (viaEmbedding σ (succEmb s) (succEmb s k)) = u (σ k)
  rw [viaEmbedding_apply]; rfl
private lemma lift_pw2 (x y : A) : lift ![x, y] (permWord Nat.zero_lt_two 1) = x * y ∧
    lift ![x, y] (permWord Nat.zero_lt_two (swap 0 1)) = y * x := by
  simp [permWord_def, lift_ofFin_succ _ Nat.zero_lt_one]
private lemma lift_pw3 (x y b : A) : lift ![x, y, b] (permWord (by decide : 0 < 3) 1) =
    x * (y * b) ∧ lift ![x, y, b] (permWord (by decide : 0 < 3) (swap 0 1)) = y * (x * b) := by
  simp [permWord_def, lift_ofFin_succ _ Nat.zero_lt_two, lift_ofFin_succ _ Nat.zero_lt_one,
    Equiv.swap_apply_def]
end
theorem eq_bot_of_idealPow_eq_bot_of_isSemiprimeRing {A : Type*} [NonUnitalRing A]
    [IsSemiprimeRing A] {I : TwoSidedIdeal A} {m : ℕ} (hm : 0 < m) (hI : idealPow I m = ⊥) :
    I = ⊥ := by
  let rec hpow : ∀ t : ℕ, idealPow I (2 ^ t) = ⊥ → I = ⊥
    | 0, h => by simpa using h
    | t + 1, h => hpow t <| le_bot_iff.mp <|
      IsSemiprimeRing.instIsSemiprimeBot.le_of_mul_self_le <| by
        rw [← idealPow_add I (by positivity) (by positivity), ← two_mul, mul_comm 2, ← pow_succ]
        exact h.le
  have hlt := Nat.lt_two_pow_self (n := m); exact hpow m (le_bot_iff.mp (by
    rw [← Nat.add_sub_cancel' hlt.le, idealPow_add I hm (by omega)]
    exact mul_le_left.trans hI.le))
section
variable {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A] [IsScalarTower F A A]
  [SMulCommClass F A A]
private lemma top_mul_pw : ∀ {r s : ℕ}, 0 < r → (hs : 0 < s) →
    IsEventuallyCommutativeDeg F A (r + s) → ∀ (τ : PFin s) {z : A},
      z ∈ idealPow (⊤ : TwoSidedIdeal A) r → ∀ u : Fin s → A,
      z * lift u (permWord hs 1) = z * lift u (permWord hs τ)
  | 0, _, hr, _, _, _, _, _, _ => by omega
  | 1, s, _, hs, hdeg, τ, z, _, u => by
    have hsat := ((isEventuallyCommutativeDeg_iff (s + 1)).mp
      (by simpa [Nat.add_comm 1 s] using hdeg)).2 s.succ_pos (viaEmbedding τ (succEmb s))
    rw [prepend_mul_pw hs z u 1, prepend_mul_pw hs z u τ, ← viaEmbeddingHom_apply, map_one]
    exact (satisfiesPermId_iff_eval_eq s.succ_pos _).mp hsat (Fin.cases z u)
  | r + 2, s, _, hs, hdeg, τ, z, hz, u => by
    rw [idealPow_succ_pos _ r.succ_pos] at hz; refine mul_induction_on hz ?_ (by simp)
      (fun _ _ ha hb ↦ by simp [ha, hb, add_mul]) (fun _ ha ↦ by simp [ha])
    intro z₁ hz₁ a _; rw [mul_assoc, mul_assoc, prepend_mul_pw hs a u 1, prepend_mul_pw hs a u τ,
      ← viaEmbeddingHom_apply, map_one]; exact top_mul_pw r.succ_pos s.succ_pos
      (by simpa only [show (r + 1) + (s + 1) = r + 2 + s from by omega] using hdeg) _ hz₁ _
/-- Commutator ideal nilpotency (`main.tex:107`). -/
theorem idealPow_commutator_eq_bot_of_isEventuallyCommutativeDeg {k : ℕ}
    (hdeg : IsEventuallyCommutativeDeg F A k) : idealPow (commutator A) ((k + 1) / 2) = ⊥ := by
  have hk2 := isEventuallyCommutativeDeg_le hdeg; by_cases hk2e : k = 2
  · subst hk2e; rw [show (2 + 1) / 2 = 1 from rfl, idealPow_one, commutator_eq_bot_iff_mul_comm]
    intro x y; simpa [(lift_pw2 x y).1, (lift_pw2 x y).2] using (satisfiesPermId_iff_eval_eq
      Nat.zero_lt_two _).mp (isEventuallyCommutativeDeg_satisfiesPermId hdeg (swap 0 1)) ![x, y]
  by_cases hk3 : k = 3
  · subst hk3; rw [show (3 + 1) / 2 = 2 from rfl, idealPow_succ_pos _ zero_lt_one, idealPow_one]
    refine le_bot_iff.mp ((TwoSidedIdeal.mul_le_mul le_rfl (le_top : commutator A ≤ ⊤)).trans ?_)
    rw [← leftMulResiduation_le_iff_mul_le, commutator_le_iff]
    simp only [mem_leftMulResiduation, mem_bot]; intro x y b _
    simpa [sub_mul, mul_assoc, lift_pw3, sub_eq_zero] using (satisfiesPermId_iff_eval_eq
      (by decide : 0 < 3) _).mp (isEventuallyCommutativeDeg_satisfiesPermId hdeg (swap 0 1))
      ![x, y, b]
  let r := (k - 2) / 2; have hr : 0 < r := by omega
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show (m + m + 1) / 2 = r + 1 from by omega, idealPow_succ_pos _ hr]
    refine le_bot_iff.mp ((TwoSidedIdeal.mul_le_mul (comm_le_top r hr) le_rfl).trans ?_)
    rw [← rightMulResiduation_le_iff_mul_le, commutator_le_iff]
    simp only [mem_rightMulResiduation, mem_bot]; intro x y z hz
    have h := top_mul_pw (by omega) zero_lt_two ((show 2 * r + 2 = m + m from by omega) ▸ hdeg)
      (swap 0 1) hz ![x, y]
    rw [(lift_pw2 x y).1, (lift_pw2 x y).2] at h; rw [mul_sub, h, sub_self]
  · rw [show (2 * m + 1 + 1) / 2 = r + 2 from by omega, idealPow_succ_pos _ r.succ_pos,
      idealPow_succ_pos _ hr]
    refine le_bot_iff.mp ((TwoSidedIdeal.mul_le_mul (TwoSidedIdeal.mul_le_mul
      (comm_le_top r hr) le_rfl) (le_top : commutator A ≤ ⊤)).trans ?_)
    rw [← leftMulResiduation_le_iff_mul_le, ← rightMulResiduation_le_iff_mul_le,
      commutator_le_iff]
    simp only [mem_rightMulResiduation, mem_leftMulResiduation, mem_bot]; intro x y z hz b _
    simpa [mul_sub, sub_mul, mul_assoc, lift_pw3, sub_eq_zero] using top_mul_pw (by omega)
      (by decide : 0 < 3) ((show 2 * r + 3 = 2 * m + 1 from by omega) ▸ hdeg) (swap 0 1) hz
      ![x, y, b]
/-- Any product of `⌈k / 2⌉ = (k + 1) / 2` commutators vanishes (`main.tex:107`). -/
theorem prod_commutator_eq_zero_of_isEventuallyCommutativeDeg {k : ℕ}
    (hdeg : IsEventuallyCommutativeDeg F A k) (a b : Fin ((k + 1) / 2) → A) :
    lift (fun i ↦ a i * b i - b i * a i)
      (permWord (by have := isEventuallyCommutativeDeg_le hdeg; omega) 1) = 0 := by
  let rec hmem : ∀ {m : ℕ} (hm : 0 < m) (f : Fin m → A), (∀ i, f i ∈ commutator A) →
      lift f (permWord hm 1) ∈ idealPow (commutator A) m
    | 0, hm, _, _ => by omega | 1, _, f, hf => by simpa [permWord_def] using hf 0
    | m' + 2, _, f, hf => by
      have hid := idealPow_add (commutator A) zero_lt_one m'.succ_pos
      rw [Nat.add_comm 1, idealPow_one] at hid; rw [hid, permWord_def,
        lift_ofFin_succ _ m'.succ_pos, Perm.coe_one, Function.id_comp, lift_ofFin_c]
      exact mul_mem_mul (hf 0) (hmem m'.succ_pos _ fun i ↦ hf i.succ)
  exact (mem_bot A).mp (idealPow_commutator_eq_bot_of_isEventuallyCommutativeDeg hdeg ▸ hmem _
    (fun i ↦ a i * b i - b i * a i) fun i ↦ mul_sub_mul_mem_commutator (a i) (b i))
/-- Semiprime eventually commutative algebras have trivial commutator ideal (`main.tex:107`). -/
theorem commutator_eq_bot_of_isEventuallyCommutative_of_isSemiprimeRing [IsSemiprimeRing A]
    (hec : IsEventuallyCommutative F A) : commutator A = ⊥ :=
  let ⟨_, hdeg⟩ := (isEventuallyCommutative_iff).mp hec
  eq_bot_of_idealPow_eq_bot_of_isSemiprimeRing
    (by have := isEventuallyCommutativeDeg_le hdeg; omega)
    (idealPow_commutator_eq_bot_of_isEventuallyCommutativeDeg hdeg)
/-- Every semiprime eventually commutative non-unital algebra is commutative (`main.tex:107`). -/
theorem mul_comm_of_isEventuallyCommutative_of_isSemiprimeRing [IsSemiprimeRing A]
    (hec : IsEventuallyCommutative F A) (x y : A) : x * y = y * x :=
  commutator_eq_bot_iff_mul_comm.mp
    (commutator_eq_bot_of_isEventuallyCommutative_of_isSemiprimeRing hec) x y
theorem mul_comm_of_isEventuallyCommutative_of_no_nilpotent_ideal
    (hnp : ∀ I : TwoSidedIdeal A, (∃ m : ℕ, 0 < m ∧ idealPow I m = ⊥) → I = ⊥)
    (hec : IsEventuallyCommutative F A) (x y : A) : x * y = y * x :=
  let ⟨_, hdeg⟩ := (isEventuallyCommutative_iff).mp hec; commutator_eq_bot_iff_mul_comm.mp
    (hnp _ ⟨_, by have := isEventuallyCommutativeDeg_le hdeg; omega,
      idealPow_commutator_eq_bot_of_isEventuallyCommutativeDeg hdeg⟩) x y
end
/-- Unital ring form (`main.tex:107`). -/
theorem commutator_pow_eq_bot_of_isEventuallyCommutativeDeg {F A : Type*} [CommRing F] [Ring A]
    [Algebra F A] {k : ℕ} (hdeg : IsEventuallyCommutativeDeg F A k) :
    (commutator A) ^ ((k + 1) / 2) = ⊥ :=
  idealPow_eq_pow (commutator A) ((k + 1) / 2) ▸
    idealPow_commutator_eq_bot_of_isEventuallyCommutativeDeg hdeg
end CommutatorNilpotency
end Papers.arxiv_2407_09666
