module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Guo, Wenchuan Hu, Hongyu Xiang, Bin
   Zhang, "Hopf algebras for the shuffle algebra and fractions from multiple zeta values",
   arXiv:2401.01372, https://arxiv.org/abs/2401.01372. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_01372/README.md.
-/

public import Papers.arxiv_2401_01372.ChenLocalityAlgebra
public import PaperLib.Algebra.HopfAlgebra.LocalityHopf
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Flat.Domain
import Mathlib.Tactic.Abel

/-!
# Locality Multi-Differential Hopf Algebra of Chen Fractions

This module formalizes Subsection 3.3 of Li Guo, Wenchuan Hu, Hongyu Xiang, and Bin Zhang,
*Hopf algebras for the shuffle algebra and fractions from multiple zeta values*
(`arXiv:2401.01372`), under standard Lean axioms:

- **Definition 3.5** (`d:chencop`, `L973–999`, `eq:deconcan`, `eq:chenrec`): `chenDiffStep`,
  `chenCoprodBase`, `chenCoprod`, `chenCoprod_one`, `chenCoprod_chenFrac_empty`,
  `chenCoprod_chenFrac_unit`, `chenCoprod_chenFrac_incExp`, `chenCoprod_chenFrac_diffDeriv`.
- **Counit & coderivation identity** (`L1000–1020`, `eq:DeltaDer`): `chenCounit`,
  `chenCoprod_comp_chenPartial`, `chenCoprod_comp_chenDiffDeriv`.
- **Proposition 3.6** (`prop:Deltacoasso` / `lem:localitycounitalcoalg`, `L1007–1066`):
  `chenCoprod_coassoc`, `chenCoprod_mem_polarLocalTensor`,
  `rTensor_chenCounit_comp_chenCoprod`, `lTensor_chenCounit_comp_chenCoprod`,
  `chenFractionSpace_localityMultiDiffCoalgebra`.
- **Proposition 3.7** (`lem:Deltahomomorphism`, `L1068–1098`, `eq:delhom`):
  `coeChenTensor_chenCoprod_lmul`, `chenCoprod_lmul`, `chenCoprod_listTensorLmul`.
- **Theorem 3.8** (`t:fchDeltalocalhopf`, `L1100–1164`): `chenCounit_lmul`,
  `chenCoprod_mem_graded_polarLocalTensor`, `ker_chenCounit_eq_pos`,
  `instLocalityBialgebraChenFractionSpace`, `instLocalityGradedBialgebraChenFractionSpace`,
  `instIsConnectedLocalityGradedBialgebraChenFractionSpace`,
  `instLocalityHopfAlgebraChenFractionSpace`,
  `instLocalityMultiDiffHopfAlgebraChenFractionSpace`,
  `chenFractionSpace_localityMultiDiffHopfAlgebra`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_01372

open Locality
open scoped TensorProduct

/-! ### Part 1: Step Operators and the Recursive Chen Coproduct `chenCoprod` -/

private lemma end_one_apply {V : Type*} [AddCommMonoid V] [Module ℚ V] (x : V) :
    (1 : V →ₗ[ℚ] V) x = x := rfl

private lemma end_mul_apply {V : Type*} [AddCommMonoid V] [Module ℚ V]
    (f g : V →ₗ[ℚ] V) (x : V) : (f * g) x = f (g x) := rfl

private lemma chenBasis_repr_sum (f : ChenFractionSpace) :
    ∑ idx ∈ (chenBasis.repr f).support, (chenBasis.repr f) idx • chenFrac idx = f := by
  have h := chenBasis.linearCombination_repr f; rw [Finsupp.linearCombination_apply] at h; exact h

/-- Tensor coderivation lift `d ↦ id ⊗ d + d ⊗ id` on
`ChenFractionSpace ⊗[ℚ] ChenFractionSpace`. -/
noncomputable def chenTensorMapSum (d : ChenFractionSpace →ₗ[ℚ] ChenFractionSpace) :
    ChenFractionSpace ⊗[ℚ] ChenFractionSpace →ₗ[ℚ]
      ChenFractionSpace ⊗[ℚ] ChenFractionSpace :=
  d.lTensor ChenFractionSpace + d.rTensor ChenFractionSpace

theorem chenTensorMapSum_def (d : ChenFractionSpace →ₗ[ℚ] ChenFractionSpace) :
    chenTensorMapSum d = d.lTensor ChenFractionSpace + d.rTensor ChenFractionSpace := by rfl

@[simp]
theorem chenTensorMapSum_tmul (d : ChenFractionSpace →ₗ[ℚ] ChenFractionSpace)
    (x y : ChenFractionSpace) :
    chenTensorMapSum d (x ⊗ₜ[ℚ] y) = x ⊗ₜ[ℚ] d y + d x ⊗ₜ[ℚ] y := by
  simp [chenTensorMapSum_def]

@[simp]
theorem chenTensorMapSum_zero : chenTensorMapSum 0 = 0 := by simp [chenTensorMapSum_def]

theorem chenTensorMapSum_add (d₁ d₂ : ChenFractionSpace →ₗ[ℚ] ChenFractionSpace) :
    chenTensorMapSum (d₁ + d₂) = chenTensorMapSum d₁ + chenTensorMapSum d₂ := by
  simp only [chenTensorMapSum_def, LinearMap.lTensor_add, LinearMap.rTensor_add]; abel

theorem chenTensorMapSum_sub (d₁ d₂ : ChenFractionSpace →ₗ[ℚ] ChenFractionSpace) :
    chenTensorMapSum (d₁ - d₂) = chenTensorMapSum d₁ - chenTensorMapSum d₂ := by
  simp only [chenTensorMapSum_def, LinearMap.lTensor_sub, LinearMap.rTensor_sub]; abel

theorem chenTensorMapSum_sum {ι : Type*} (s : Finset ι)
    (f : ι → ChenFractionSpace →ₗ[ℚ] ChenFractionSpace) :
    chenTensorMapSum (∑ i ∈ s, f i) = ∑ i ∈ s, chenTensorMapSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, chenTensorMapSum_add, ih]

private lemma chenTensorMapSum_comm {d₁ d₂ : ChenFractionSpace →ₗ[ℚ] ChenFractionSpace}
    (hcomm : d₁ ∘ₗ d₂ = d₂ ∘ₗ d₁) :
    chenTensorMapSum d₁ ∘ₗ chenTensorMapSum d₂ = chenTensorMapSum d₂ ∘ₗ chenTensorMapSum d₁ := by
  apply TensorProduct.ext'; intro x y
  have h12 : d₁ (d₂ x) = d₂ (d₁ x) := DFunLike.congr_fun hcomm x
  have h12y : d₁ (d₂ y) = d₂ (d₁ y) := DFunLike.congr_fun hcomm y
  simp only [LinearMap.comp_apply, chenTensorMapSum_tmul, map_add, h12, h12y]; abel

/-- Difference step operator `id ⊗ d_{i,j} + d_{i,j} ⊗ id` on
`ChenFractionSpace ⊗[ℚ] ChenFractionSpace`. -/
noncomputable def chenDiffStep (i j : ℕ) :
    ChenFractionSpace ⊗[ℚ] ChenFractionSpace →ₗ[ℚ]
      ChenFractionSpace ⊗[ℚ] ChenFractionSpace :=
  chenTensorMapSum (chenDiffDeriv i j)

theorem chenDiffStep_def (i j : ℕ) :
    chenDiffStep i j = chenTensorMapSum (chenDiffDeriv i j) := by rfl

@[simp]
theorem chenDiffStep_tmul (i j : ℕ) (x y : ChenFractionSpace) :
    chenDiffStep i j (x ⊗ₜ[ℚ] y) =
      x ⊗ₜ[ℚ] chenDiffDeriv i j y + chenDiffDeriv i j x ⊗ₜ[ℚ] y := by
  rw [chenDiffStep_def, chenTensorMapSum_tmul]

theorem chenDiffStep_comm (i₁ j₁ i₂ j₂ : ℕ) :
    chenDiffStep i₁ j₁ ∘ₗ chenDiffStep i₂ j₂ = chenDiffStep i₂ j₂ ∘ₗ chenDiffStep i₁ j₁ :=
  chenTensorMapSum_comm (chenDiffDeriv_comm i₁ j₁ i₂ j₂)

private lemma list_ofFn_pow_succ_at {M : Type*} [Monoid M] (n : ℕ)
    (T : Fin n → M) (hcomm : ∀ i j, Commute (T i) (T j)) (e : Fin n → ℕ) (r₀ : Fin n) :
    (List.ofFn fun r : Fin n ↦ T r ^ (if r = r₀ then e r + 1 else e r)).prod =
      T r₀ * (List.ofFn fun r : Fin n ↦ T r ^ e r).prod := by
  induction n with
  | zero => exact r₀.elim0
  | succ m ihm =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    refine Fin.cases ?_ (fun r' ↦ ?_) r₀
    · simp only [↓reduceIte, Fin.succ_ne_zero]; rw [pow_succ', mul_assoc]
    · have h0ne : (0 : Fin (m + 1)) ≠ r'.succ := (Fin.succ_ne_zero r').symm
      simp only [h0ne, ↓reduceIte, Fin.succ_inj]
      rw [ihm (fun i ↦ T i.succ) (fun i j ↦ hcomm i.succ j.succ) (fun i ↦ e i.succ) r',
        ← mul_assoc, ((hcomm 0 r'.succ).pow_left (e 0)).eq, mul_assoc]

private noncomputable def chenIdxDeriv (xs : List ℕ+) (r : ℕ) :
    ChenFractionSpace →ₗ[ℚ] ChenFractionSpace :=
  if hr : r < xs.length then
    chenDiffDeriv (xs[r]).val (if h : 0 < r then (xs[r - 1]'(by omega)).val else 0)
  else 0

private lemma chenIdxDeriv_of_lt (xs : List ℕ+) {r : ℕ} (hr : r < xs.length) : chenIdxDeriv xs r =
    chenDiffDeriv (xs[r]).val (if h : 0 < r then (xs[r - 1]'(by omega)).val else 0) := by
  rw [chenIdxDeriv]; split_ifs <;> rfl

private lemma chenIdxDeriv_comm (xs : List ℕ+) (r₁ r₂ : ℕ) :
    chenIdxDeriv xs r₁ ∘ₗ chenIdxDeriv xs r₂ = chenIdxDeriv xs r₂ ∘ₗ chenIdxDeriv xs r₁ := by
  by_cases h1 : r₁ < xs.length <;> by_cases h2 : r₂ < xs.length
  · rw [chenIdxDeriv_of_lt xs h1, chenIdxDeriv_of_lt xs h2, chenDiffDeriv_comm]
  all_goals simp [chenIdxDeriv, *]

private lemma commute_chenPartial_chenIdxDeriv (k : ℕ) (xs : List ℕ+) (r : ℕ) :
    Commute (chenPartial k) (chenIdxDeriv xs r) := by
  change chenPartial k ∘ₗ chenIdxDeriv xs r = chenIdxDeriv xs r ∘ₗ chenPartial k
  by_cases hr : r < xs.length
  · rw [chenIdxDeriv_of_lt xs hr, chenDiffDeriv_def, LinearMap.comp_sub, LinearMap.sub_comp,
      chenPartial_comm k _, chenPartial_comm k _]
  · simp [chenIdxDeriv, hr]

private noncomputable def chenIdxStep (xs : List ℕ+) (r : ℕ) :
    ChenFractionSpace ⊗[ℚ] ChenFractionSpace →ₗ[ℚ]
      ChenFractionSpace ⊗[ℚ] ChenFractionSpace :=
  chenTensorMapSum (chenIdxDeriv xs r)

private lemma chenIdxStep_of_lt (xs : List ℕ+) {r : ℕ} (hr : r < xs.length) : chenIdxStep xs r =
    chenDiffStep (xs[r]).val (if h : 0 < r then (xs[r - 1]'(by omega)).val else 0) := by
  rw [chenIdxStep, chenIdxDeriv_of_lt xs hr, chenDiffStep_def]

private lemma commute_chenIdxStep (xs : List ℕ+) (r₁ r₂ : ℕ) :
    Commute (chenIdxStep xs r₁) (chenIdxStep xs r₂) :=
  chenTensorMapSum_comm (chenIdxDeriv_comm xs r₁ r₂)

private lemma commute_chenTensorMapSum_chenIdxStep (k : ℕ) (xs : List ℕ+) (r : ℕ) :
    Commute (chenTensorMapSum (chenPartial k)) (chenIdxStep xs r) :=
  chenTensorMapSum_comm (commute_chenPartial_chenIdxDeriv k xs r)

/-- Base deconcatenation sum for a unit-exponent Chen fraction on `xs`. -/
noncomputable def chenCoprodBase (xs : List ℕ+) (hnodup : xs.Nodup) :
    ChenFractionSpace ⊗[ℚ] ChenFractionSpace :=
  ∑ j ∈ Finset.range (xs.length + 1),
    chenFrac (ChenIdx.unitOfVars (xs.take j) (hnodup.sublist (List.take_sublist j xs))) ⊗ₜ[ℚ]
      chenFrac (ChenIdx.unitOfVars (xs.drop j) (hnodup.sublist (List.drop_sublist j xs)))

theorem chenCoprodBase_def (xs : List ℕ+) (hnodup : xs.Nodup) : chenCoprodBase xs hnodup =
    ∑ j ∈ Finset.range (xs.length + 1),
      chenFrac (ChenIdx.unitOfVars (xs.take j) (hnodup.sublist (List.take_sublist j xs))) ⊗ₜ[ℚ]
        chenFrac (ChenIdx.unitOfVars (xs.drop j)
          (hnodup.sublist (List.drop_sublist j xs))) := by rfl

/-- Explicit coproduct value associated to parallel exponent and variable lists `(s, xs)`. -/
noncomputable def chenCoprodOfLists (s xs : List ℕ+) (hlen : s.length = xs.length)
    (hnodup : xs.Nodup) : ChenFractionSpace ⊗[ℚ] ChenFractionSpace :=
  (∏ r : Fin s.length, (((s[r]).val - 1).factorial : ℚ))⁻¹ •
    ((List.ofFn fun r : Fin s.length ↦
        (chenDiffStep (xs[r.val]'(hlen ▸ r.isLt)).val
          (if h : 0 < r.val then (xs[r.val - 1]'(by omega)).val else 0)) ^
          ((s[r]).val - 1)).prod
      (chenCoprodBase xs hnodup))

/-- Definition 3.5 (`d:chencop`): the recursive Chen coproduct
$\Delta^{\mathrm{Ch}} : \mathbb{Q} F^{\mathrm{Ch}} \to
\mathbb{Q} F^{\mathrm{Ch}} \otimes_{\mathbb{Q}} \mathbb{Q} F^{\mathrm{Ch}}$. -/
noncomputable def chenCoprod :
    ChenFractionSpace →ₗ[ℚ] ChenFractionSpace ⊗[ℚ] ChenFractionSpace :=
  chenBasis.constr ℚ fun idx ↦
    chenCoprodOfLists (idx.entries.map Prod.fst) (idx.entries.map Prod.snd)
      (by simp) idx.nodup_vars

theorem chenCoprod_def : chenCoprod = chenBasis.constr ℚ fun idx ↦
    chenCoprodOfLists (idx.entries.map Prod.fst) (idx.entries.map Prod.snd)
      (by simp) idx.nodup_vars := by rfl

private lemma zip_map_fst_snd {α β : Type*} :
    ∀ l : List (α × β), List.zip (l.map Prod.fst) (l.map Prod.snd) = l
  | [] => rfl
  | p :: rest => congrArg (p :: ·) (zip_map_fst_snd rest)

private lemma chenIdx_eq_ofLists_self (idx : ChenIdx) :
    idx = ChenIdx.ofLists (idx.entries.map Prod.fst) (idx.entries.map Prod.snd)
      (by simp) idx.nodup_vars := by
  ext1; rw [ChenIdx.ofLists_entries, zip_map_fst_snd]

private lemma map_fst_zip_eq {α β : Type*} :
    ∀ (s : List α) (xs : List β), s.length = xs.length → (List.zip s xs).map Prod.fst = s
  | [], [], _ => rfl
  | a :: s, _ :: xs, h => congrArg (a :: ·) (map_fst_zip_eq s xs (Nat.succ.inj h))

private lemma map_snd_zip_eq {α β : Type*} :
    ∀ (s : List α) (xs : List β), s.length = xs.length → (List.zip s xs).map Prod.snd = xs
  | [], [], _ => rfl
  | _ :: s, b :: xs, h => congrArg (b :: ·) (map_snd_zip_eq s xs (Nat.succ.inj h))

private lemma chenCoprodOfLists_congr {s₁ s₂ xs₁ xs₂ : List ℕ+}
    (h1 : s₁.length = xs₁.length) (hn1 : xs₁.Nodup)
    (h2 : s₂.length = xs₂.length) (hn2 : xs₂.Nodup)
    (hs : s₁ = s₂) (hxs : xs₁ = xs₂) :
    chenCoprodOfLists s₁ xs₁ h1 hn1 = chenCoprodOfLists s₂ xs₂ h2 hn2 := by
  subst hs hxs; rfl

theorem chenCoprod_chenFrac_ofLists (s xs : List ℕ+) (hlen : s.length = xs.length)
    (hnodup : xs.Nodup) :
    chenCoprod (chenFrac (ChenIdx.ofLists s xs hlen hnodup)) =
      (∏ r : Fin s.length, (((s[r]).val - 1).factorial : ℚ))⁻¹ •
        ((List.ofFn fun r : Fin s.length ↦
            (chenDiffStep (xs[r.val]'(hlen ▸ r.isLt)).val
              (if h : 0 < r.val then (xs[r.val - 1]'(by omega)).val else 0)) ^
              ((s[r]).val - 1)).prod
          (chenCoprodBase xs hnodup)) := by
  change (chenBasis.constr ℚ _) (chenBasis (ChenIdx.ofLists s xs hlen hnodup)) = _
  rw [Module.Basis.constr_basis]
  refine chenCoprodOfLists_congr _ _ hlen hnodup ?_ ?_
  · rw [ChenIdx.ofLists_entries, map_fst_zip_eq s xs hlen]
  · rw [ChenIdx.ofLists_entries, map_snd_zip_eq s xs hlen]

private lemma chenCoprod_chenFrac_ofLists_idxStep (s xs : List ℕ+)
    (hlen : s.length = xs.length) (hnodup : xs.Nodup) :
    chenCoprod (chenFrac (ChenIdx.ofLists s xs hlen hnodup)) =
      (∏ r : Fin s.length, (((s[r]).val - 1).factorial : ℚ))⁻¹ •
        ((List.ofFn fun r : Fin s.length ↦ chenIdxStep xs r.val ^ ((s[r]).val - 1)).prod
          (chenCoprodBase xs hnodup)) := by
  rw [chenCoprod_chenFrac_ofLists]; congr 2
  refine congrArg List.prod (List.ext_getElem (by simp) fun k hk₁ _ ↦ ?_)
  have hk : k < s.length := by simpa using hk₁
  simp only [List.getElem_ofFn, chenIdxStep_of_lt xs (hlen ▸ hk)]

/-- Base deconcatenation clause (`eq:deconcan`) for unit-exponent Chen fractions
$\binom{1, \dots, 1}{x_{i_1}, \dots, x_{i_k}}$. -/
theorem chenCoprod_chenFrac_unit (xs : List ℕ+) (hnodup : xs.Nodup) :
    chenCoprod (chenFrac (ChenIdx.unitOfVars xs hnodup)) =
      ∑ j ∈ Finset.range (xs.length + 1),
        chenFrac (ChenIdx.unitOfVars (xs.take j)
            (hnodup.sublist (List.take_sublist j xs))) ⊗ₜ[ℚ]
          chenFrac (ChenIdx.unitOfVars (xs.drop j)
            (hnodup.sublist (List.drop_sublist j xs))) := by
  rw [ChenIdx.unitOfVars_def, chenCoprod_chenFrac_ofLists_idxStep]
  have hfact : (∏ r : Fin (List.replicate xs.length (1 : ℕ+)).length,
      ((((List.replicate xs.length (1 : ℕ+))[r]).val - 1).factorial : ℚ)) = 1 :=
    Finset.prod_eq_one fun r _ ↦ by simp
  have hrep :
      (List.ofFn fun r : Fin (List.replicate xs.length (1 : ℕ+)).length ↦
        chenIdxStep xs r.val ^ (((List.replicate xs.length (1 : ℕ+))[r]).val - 1)) =
      List.replicate (List.replicate xs.length (1 : ℕ+)).length 1 :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [hfact, inv_one, one_smul, hrep, List.prod_replicate, one_pow, end_one_apply,
    chenCoprodBase_def]

theorem chenCoprod_chenFrac_unit_eq_base (xs : List ℕ+) (hnodup : xs.Nodup) :
    chenCoprod (chenFrac (ChenIdx.unitOfVars xs hnodup)) = chenCoprodBase xs hnodup :=
  (chenCoprod_chenFrac_unit xs hnodup).trans (chenCoprodBase_def xs hnodup).symm

@[simp, grind =]
theorem chenCoprod_chenFrac_empty :
    chenCoprod (chenFrac ChenIdx.empty) =
      chenFrac ChenIdx.empty ⊗ₜ[ℚ] chenFrac ChenIdx.empty := by
  simpa [ChenIdx.unitOfVars_def] using chenCoprod_chenFrac_unit [] List.nodup_nil

/-- Base unit clause $\Delta^{\mathrm{Ch}}(1) = 1 \otimes 1$. -/
@[grind =]
theorem chenCoprod_one : chenCoprod (1 : ChenFractionSpace) = 1 ⊗ₜ[ℚ] 1 := by
  rw [one_eq_chenFrac_empty, chenCoprod_chenFrac_empty]

private lemma prod_factorial_set_succ (s : List ℕ+) (r₀ : Fin s.length) :
    (∏ r : Fin (s.set r₀.val (s[r₀] + 1)).length,
        ((((s.set r₀.val (s[r₀] + 1))[r]).val - 1).factorial : ℚ)) =
      (s[r₀].val : ℚ) * ∏ r : Fin s.length, (((s[r]).val - 1).factorial : ℚ) := by
  let s' := s.set r₀.val (s[r₀] + 1)
  let castFin : Fin s.length ≃ Fin s'.length := finCongr List.length_set.symm
  rw [← Equiv.prod_comp castFin]
  have hsplit : ∀ r : Fin s.length, (((s'[castFin r]).val - 1).factorial : ℚ) =
      (if r = r₀ then (s[r₀].val : ℚ) else 1) * (((s[r]).val - 1).factorial : ℚ) := fun r ↦ by
    change (((s'[r.val]'(by simp [s'])).val - 1).factorial : ℚ) = _
    by_cases hrr : r = r₀
    · subst hrr
      simp only [s', List.getElem_set_self, ↓reduceIte, PNat.add_coe, PNat.val_ofNat,
        Nat.add_sub_cancel]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero s[r].ne_zero
      rw [hm, Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]
    · simp [s', List.getElem_set_ne (fun h ↦ hrr (Fin.ext h.symm)), hrr]
  rw [Finset.prod_congr rfl fun r _ ↦ hsplit r]
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma list_ofFn_pow_set_succ (s : List ℕ+) (r₀ : Fin s.length)
    (T : ℕ → ChenFractionSpace ⊗[ℚ] ChenFractionSpace →ₗ[ℚ]
      ChenFractionSpace ⊗[ℚ] ChenFractionSpace)
    (hcomm : ∀ i j, Commute (T i) (T j)) :
    (List.ofFn fun r : Fin (s.set r₀.val (s[r₀] + 1)).length ↦
        T r.val ^ (((s.set r₀.val (s[r₀] + 1))[r]).val - 1)).prod =
      T r₀.val * (List.ofFn fun r : Fin s.length ↦ T r.val ^ (s[r].val - 1)).prod := by
  let s' := s.set r₀.val (s[r₀] + 1)
  have hop :
      (List.ofFn fun r : Fin s'.length ↦ T r.val ^ ((s'[r]).val - 1)) =
        List.ofFn fun r : Fin s.length ↦
          T r.val ^ (if r = r₀ then (s[r].val - 1) + 1 else s[r].val - 1) := by
    refine List.ext_getElem (by simp [s']) fun k hk₁ _ ↦ ?_
    have hks : k < s.length := by simpa [s'] using hk₁
    simp only [List.getElem_ofFn]; congr 1
    change (s'[k]'(by simpa [s'] using hk₁)).val - 1 = _
    by_cases hk : k = r₀.val
    · have hfin : (⟨k, hks⟩ : Fin s.length) = r₀ := Fin.ext hk
      rw [ite_eq_left hfin, hfin]
      simp only [s', hk, List.getElem_set_self, PNat.add_coe, PNat.val_ofNat]
      have := s[r₀].pos; omega
    · rw [ite_eq_right (fun h ↦ hk (congrArg Fin.val h))]
      simp [s', List.getElem_set_ne (Ne.symm hk)]
  rw [show (List.ofFn fun r : Fin s'.length ↦ T r.val ^ ((s'[r]).val - 1)).prod =
      (List.ofFn fun r : Fin s.length ↦
        T r.val ^ (if r = r₀ then (s[r].val - 1) + 1 else s[r].val - 1)).prod
    from congrArg List.prod hop]
  exact list_ofFn_pow_succ_at s.length (fun r : Fin s.length ↦ T r.val)
    (fun r₁ r₂ ↦ hcomm r₁.val r₂.val) (fun r ↦ s[r].val - 1) r₀

/-- Recursive exponent-raising formula (`eq:chenrec`) for `chenCoprod`. -/
theorem chenCoprod_chenFrac_incExp (idx : ChenIdx) (r₀ : Fin idx.entries.length) :
    chenCoprod (chenFrac (idx.incExp r₀)) =
      ((idx.entries[r₀]).1.val : ℚ)⁻¹ •
        chenDiffStep (idx.entries[r₀]).2.val
          (if h : 0 < r₀.val then (idx.entries[r₀.val - 1]).2.val else 0)
          (chenCoprod (chenFrac idx)) := by
  let s := idx.entries.map Prod.fst; let xs := idx.entries.map Prod.snd
  have hlen : s.length = xs.length := by simp [s, xs]
  let r_s : Fin s.length := ⟨r₀.val, by simp [s]⟩
  let s' := s.set r_s.val (s[r_s] + 1)
  have hinc : idx.incExp r₀ = ChenIdx.ofLists s' xs (by simp [s', hlen]) idx.nodup_vars := by
    ext1; rw [ChenIdx.incExp_entries, ChenIdx.ofLists_entries]
    refine List.ext_getElem (by simp [s', s, xs, hlen]) fun k _ _ ↦ ?_
    by_cases hkr : k = r₀.val
    · subst hkr; simp [s', s, xs, r_s]
    · simp [s', s, xs, r_s, List.getElem_set_ne (Ne.symm hkr)]
  have hchen_eq : chenFrac idx = chenFrac (ChenIdx.ofLists s xs hlen idx.nodup_vars) :=
    congrArg chenFrac (chenIdx_eq_ofLists_self idx)
  rw [hinc, chenCoprod_chenFrac_ofLists_idxStep, hchen_eq, chenCoprod_chenFrac_ofLists_idxStep,
    map_smul, smul_smul]
  have hr_fst : (s[r_s].val : ℚ) = ((idx.entries[r₀]).1.val : ℚ) := by simp [s, r_s]
  have hstep_eq : chenIdxStep xs r_s.val = chenDiffStep (idx.entries[r₀]).2.val
      (if h : 0 < r₀.val then (idx.entries[r₀.val - 1]).2.val else 0) := by
    rw [chenIdxStep_of_lt xs (hlen ▸ r_s.isLt)]; by_cases hr : 0 < r₀.val <;> simp [hr, xs, r_s]
  rw [prod_factorial_set_succ s r_s, hr_fst, mul_inv]; congr 1
  rw [list_ofFn_pow_set_succ s r_s (chenIdxStep xs) (commute_chenIdxStep xs), hstep_eq,
    end_mul_apply]

/-- Difference-derivation coderivation identity on basis Chen fractions (`L996–998`). -/
theorem chenCoprod_chenFrac_diffDeriv (idx : ChenIdx) (r : Fin idx.entries.length) :
    chenCoprod (chenDiffDeriv (idx.entries[r]).2.val
        (if h : 0 < r.val then (idx.entries[r.val - 1]).2.val else 0) (chenFrac idx)) =
      chenDiffStep (idx.entries[r]).2.val
        (if h : 0 < r.val then (idx.entries[r.val - 1]).2.val else 0)
        (chenCoprod (chenFrac idx)) := by
  rw [chenDiffDeriv_chenFrac_step idx r, map_smul, chenCoprod_chenFrac_incExp idx r, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (idx.entries[r]).1.ne_zero), one_smul]

/-! ### Part 2: Locality Coderivation Property for `chenPartial` and `chenDiffDeriv` -/

private noncomputable def chenVarsOrderSubmodule (xs : List ℕ+) (hnodup : xs.Nodup) :
    Submodule ℚ ChenFractionSpace :=
  Submodule.span ℚ
    {f | ∃ (t : List ℕ+) (ht : t.length = xs.length),
      f = chenFrac (ChenIdx.ofLists t xs ht hnodup)}

private lemma chenFrac_ofLists_mem_chenVarsOrderSubmodule (t xs : List ℕ+)
    (ht : t.length = xs.length) (hnodup : xs.Nodup) :
    chenFrac (ChenIdx.ofLists t xs ht hnodup) ∈ chenVarsOrderSubmodule xs hnodup :=
  Submodule.subset_span ⟨t, ht, rfl⟩

private lemma chenPartial_mem_chenVarsOrderSubmodule (k : ℕ) (xs : List ℕ+)
    (hnodup : xs.Nodup) {x : ChenFractionSpace}
    (hx : x ∈ chenVarsOrderSubmodule xs hnodup) :
    chenPartial k x ∈ chenVarsOrderSubmodule xs hnodup := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun q _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ q ha) hx
  rintro _ ⟨t, ht, rfl⟩
  by_cases hk : 0 < k
  · let kp : ℕ+ := ⟨k, hk⟩
    by_cases hmem : kp ∈ (ChenIdx.ofLists t xs ht hnodup).varFinset
    · obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp (ChenIdx.mem_varFinset_iff.mp hmem)
      let r : Fin (ChenIdx.ofLists t xs ht hnodup).entries.length := ⟨m, by simpa using hm⟩
      have hr : ((ChenIdx.ofLists t xs ht hnodup).entries[r]).2.val = k := by
        have h2 : ((ChenIdx.ofLists t xs ht hnodup).entries[r]).2 = kp := by simpa [r] using hget
        exact congrArg PNat.val h2
      rw [← hr, chenPartial_chenFrac_of_eq]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      split_ifs
      · let j' : Fin t.length := ⟨j.val, by simpa [ChenIdx.ofLists_entries, ht] using j.isLt⟩
        rw [show (ChenIdx.ofLists t xs ht hnodup).incExp j =
              (ChenIdx.ofLists t xs ht hnodup).incExp
                ⟨j'.val, by simp [ChenIdx.ofLists_entries, ← ht]⟩ from rfl,
          ChenIdx.incExp_ofLists t xs ht hnodup j']
        exact Submodule.smul_mem _ _ (chenFrac_ofLists_mem_chenVarsOrderSubmodule _ xs _ hnodup)
      · exact Submodule.zero_mem _
    · change chenPartial kp.val _ ∈ _; rw [chenPartial_chenFrac_of_notMem hmem]; simp
  · simp [Nat.eq_zero_of_not_pos hk]

private lemma chenIdxDeriv_mem_chenVarsOrderSubmodule (r : ℕ) (xs : List ℕ+)
    (hnodup : xs.Nodup) {x : ChenFractionSpace}
    (hx : x ∈ chenVarsOrderSubmodule xs hnodup) :
    chenIdxDeriv xs r x ∈ chenVarsOrderSubmodule xs hnodup := by
  by_cases hr : r < xs.length
  · rw [chenIdxDeriv_of_lt xs hr, chenDiffDeriv_apply]
    exact Submodule.sub_mem _ (chenPartial_mem_chenVarsOrderSubmodule _ xs hnodup hx)
      (chenPartial_mem_chenVarsOrderSubmodule _ xs hnodup hx)
  · simp [chenIdxDeriv, hr]

private lemma chenCoprod_idxDeriv_of_mem_varsOrder (xs : List ℕ+) (hnodup : xs.Nodup)
    (r : ℕ) {x : ChenFractionSpace} (hx : x ∈ chenVarsOrderSubmodule xs hnodup) :
    chenCoprod (chenIdxDeriv xs r x) = chenIdxStep xs r (chenCoprod x) := by
  by_cases hr : r < xs.length
  · rw [chenIdxDeriv_of_lt xs hr, chenIdxStep_of_lt xs hr]
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by simp only [map_add, ha, hb])
      (fun q _ _ ha ↦ by simp only [map_smul, ha]) hx
    rintro _ ⟨t, ht, rfl⟩
    let r' : Fin (ChenIdx.ofLists t xs ht hnodup).entries.length :=
      ⟨r, by simp [ChenIdx.ofLists_entries, ht, hr]⟩
    have h1 : ((ChenIdx.ofLists t xs ht hnodup).entries[r']).2.val = (xs[r]).val := by
      simp [r', ChenIdx.ofLists_entries]
    have h2 : (if h : 0 < r'.val then ((ChenIdx.ofLists t xs ht hnodup).entries[r'.val - 1]).2.val
          else 0) = if h : 0 < r then (xs[r - 1]'(by omega)).val else 0 := by
      by_cases hr0 : 0 < r <;> simp [hr0, r', ChenIdx.ofLists_entries]
    rw [← h1, ← h2]; exact chenCoprod_chenFrac_diffDeriv (ChenIdx.ofLists t xs ht hnodup) r'
  · simp [chenIdxDeriv, chenIdxStep, hr]

private lemma chenCoprod_pow_idxDeriv_of_mem_varsOrder (xs : List ℕ+) (hnodup : xs.Nodup)
    (r e : ℕ) {x : ChenFractionSpace} (hx : x ∈ chenVarsOrderSubmodule xs hnodup) :
    chenCoprod ((chenIdxDeriv xs r ^ e) x) = (chenIdxStep xs r ^ e) (chenCoprod x) ∧
      (chenIdxDeriv xs r ^ e) x ∈ chenVarsOrderSubmodule xs hnodup := by
  induction e with
  | zero => simp [hx]
  | succ m ihm =>
    rw [pow_succ', pow_succ', end_mul_apply, end_mul_apply,
      chenCoprod_idxDeriv_of_mem_varsOrder xs hnodup r ihm.2, ihm.1]
    exact ⟨rfl, chenIdxDeriv_mem_chenVarsOrderSubmodule r xs hnodup ihm.2⟩

private lemma chenCoprod_list_prod_idxDeriv_of_mem_varsOrder (xs : List ℕ+) (hnodup : xs.Nodup)
    (L : List (ℕ × ℕ)) {x : ChenFractionSpace} (hx : x ∈ chenVarsOrderSubmodule xs hnodup) :
    chenCoprod ((L.map fun p ↦ chenIdxDeriv xs p.1 ^ p.2).prod x) =
        (L.map fun p ↦ chenIdxStep xs p.1 ^ p.2).prod (chenCoprod x) ∧
      (L.map fun p ↦ chenIdxDeriv xs p.1 ^ p.2).prod x ∈ chenVarsOrderSubmodule xs hnodup := by
  induction L with
  | nil => simp [hx]
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, end_mul_apply]
    have hp := chenCoprod_pow_idxDeriv_of_mem_varsOrder xs hnodup p.1 p.2 ih.2
    exact ⟨hp.1.trans (congrArg _ ih.1), hp.2⟩

private lemma chenCoprod_chenPartial_unit (k : ℕ) (xs : List ℕ+) (hnodup : xs.Nodup) :
    chenCoprod (chenPartial k (chenFrac (ChenIdx.unitOfVars xs hnodup))) =
      chenTensorMapSum (chenPartial k)
        (chenCoprod (chenFrac (ChenIdx.unitOfVars xs hnodup))) := by
  by_cases hk : 0 < k
  · let kp : ℕ+ := ⟨k, hk⟩
    by_cases hmem : kp ∈ xs.toFinset
    · obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hmem)
      let r : Fin xs.length := ⟨m, hm⟩
      have hr : (xs[r]).val = k := congrArg PNat.val hget
      rw [← hr, chenPartial_eq_sum_chenDiffDeriv xs r,
        LinearMap.sum_apply, map_sum, chenTensorMapSum_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← chenIdxDeriv_of_lt xs (by omega)]
      exact chenCoprod_idxDeriv_of_mem_varsOrder xs hnodup j.val (by
        rw [ChenIdx.unitOfVars_def]; exact chenFrac_ofLists_mem_chenVarsOrderSubmodule _ _ _ _)
    · change chenCoprod (chenPartial kp.val _) = chenTensorMapSum (chenPartial kp.val) _
      have hnot_sub : ∀ l : List ℕ+, List.Sublist l xs → ∀ hl,
          kp ∉ (ChenIdx.unitOfVars l hl).varFinset := fun l hl _ h ↦
        hmem (List.mem_toFinset.mpr (hl.subset (List.mem_toFinset.mp (by simpa using h))))
      rw [chenPartial_chenFrac_of_notMem (hnot_sub xs (List.Sublist.refl xs) hnodup), map_zero,
        chenCoprod_chenFrac_unit, map_sum, eq_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [chenTensorMapSum_tmul,
        chenPartial_chenFrac_of_notMem (hnot_sub _ (List.take_sublist j xs) _),
        chenPartial_chenFrac_of_notMem (hnot_sub _ (List.drop_sublist j xs) _),
        TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]
  · simp [Nat.eq_zero_of_not_pos hk]

private lemma chenCoprod_chenPartial_ofLists (k : ℕ) (s xs : List ℕ+)
    (hlen : s.length = xs.length) (hnodup : xs.Nodup) :
    chenCoprod (chenPartial k (chenFrac (ChenIdx.ofLists s xs hlen hnodup))) =
      chenTensorMapSum (chenPartial k)
        (chenCoprod (chenFrac (ChenIdx.ofLists s xs hlen hnodup))) := by
  let L : List (ℕ × ℕ) := List.ofFn fun r : Fin s.length ↦ (r.val, s[r].val - 1)
  have hL_op :
      (List.ofFn fun r : Fin s.length ↦
        (chenDiffDeriv (xs[r.val]'(hlen ▸ r.isLt)).val
          (if h : 0 < r.val then (xs[r.val - 1]'(by omega)).val else 0)) ^ (s[r].val - 1)) =
      L.map fun p ↦ chenIdxDeriv xs p.1 ^ p.2 :=
    List.ext_getElem (by simp [L]) fun i hi₁ _ ↦ by
      have hi : i < s.length := by simpa using hi₁
      simp only [List.getElem_map, List.getElem_ofFn, L, chenIdxDeriv_of_lt xs (hlen ▸ hi)]
  have hL_step : (List.ofFn fun r : Fin s.length ↦ chenIdxStep xs r.val ^ (s[r].val - 1)) =
      L.map fun p ↦ chenIdxStep xs p.1 ^ p.2 :=
    List.ext_getElem (by simp [L]) fun i _ _ ↦ by simp [L]
  have hcomm_op : Commute (chenPartial k) ((L.map fun p ↦ chenIdxDeriv xs p.1 ^ p.2).prod) :=
    Commute.list_prod_right _ _ fun _ hf ↦ by
      rcases List.mem_map.mp hf with ⟨p, _, rfl⟩
      exact Commute.pow_right (commute_chenPartial_chenIdxDeriv k xs p.1) _
  have hcomm_step : Commute (chenTensorMapSum (chenPartial k))
      ((L.map fun p ↦ chenIdxStep xs p.1 ^ p.2).prod) :=
    Commute.list_prod_right _ _ fun _ hf ↦ by
      rcases List.mem_map.mp hf with ⟨p, _, rfl⟩
      exact Commute.pow_right (commute_chenTensorMapSum_chenIdxStep k xs p.1) _
  have hbase_mem :
      chenFrac (ChenIdx.unitOfVars xs hnodup) ∈ chenVarsOrderSubmodule xs hnodup := by
    rw [ChenIdx.unitOfVars_def]; exact chenFrac_ofLists_mem_chenVarsOrderSubmodule _ xs _ hnodup
  conv_lhs => rw [chenFrac_eq_prod_chenDiffDeriv_replicate_one s xs hlen hnodup, hL_op]
  conv_rhs =>
    rw [chenCoprod_chenFrac_ofLists_idxStep, ← chenCoprod_chenFrac_unit_eq_base, hL_step]
  rw [map_smul, map_smul, map_smul]; congr 1
  rw [← end_mul_apply (chenPartial k), hcomm_op.eq, end_mul_apply,
    (chenCoprod_list_prod_idxDeriv_of_mem_varsOrder xs hnodup L
      (chenPartial_mem_chenVarsOrderSubmodule k xs hnodup hbase_mem)).1,
    chenCoprod_chenPartial_unit k xs hnodup,
    ← end_mul_apply _ (chenTensorMapSum (chenPartial k)), ← hcomm_step.eq, end_mul_apply]

/-- Equation `eq:DeltaDer`: every partial derivation `chenPartial k` is a coderivation for
`chenCoprod`. -/
theorem chenCoprod_comp_chenPartial (k : ℕ) :
    chenCoprod ∘ₗ chenPartial k = chenTensorMapSum (chenPartial k) ∘ₗ chenCoprod := by
  apply chenBasis.ext; intro idx
  change chenCoprod (chenPartial k (chenFrac idx)) =
    chenTensorMapSum (chenPartial k) (chenCoprod (chenFrac idx))
  rw [chenIdx_eq_ofLists_self idx]
  exact chenCoprod_chenPartial_ofLists k _ _ (by simp) idx.nodup_vars

/-- Pointwise coderivation identity for `chenPartial k`. -/
theorem chenCoprod_chenPartial_apply (k : ℕ) (f : ChenFractionSpace) :
    chenCoprod (chenPartial k f) = chenTensorMapSum (chenPartial k) (chenCoprod f) :=
  DFunLike.congr_fun (chenCoprod_comp_chenPartial k) f

/-- Every difference derivation `chenDiffDeriv i j` is a coderivation for `chenCoprod`. -/
theorem chenCoprod_comp_chenDiffDeriv (i j : ℕ) :
    chenCoprod ∘ₗ chenDiffDeriv i j = chenDiffStep i j ∘ₗ chenCoprod := by
  simp only [chenDiffDeriv_def, chenDiffStep_def, LinearMap.comp_sub, chenTensorMapSum_sub,
    LinearMap.sub_comp, chenCoprod_comp_chenPartial]

/-- Pointwise coderivation identity for `chenDiffDeriv i j`. -/
theorem chenCoprod_chenDiffDeriv_apply (i j : ℕ) (f : ChenFractionSpace) :
    chenCoprod (chenDiffDeriv i j f) = chenDiffStep i j (chenCoprod f) :=
  DFunLike.congr_fun (chenCoprod_comp_chenDiffDeriv i j) f

/-! ### Part 3: Counit, Coassociativity, Polar Compatibility, and Multi-Diff Coalgebra -/

private lemma chenIdx_unit_or_exists_decExp (idx : ChenIdx) :
    idx = ChenIdx.unitOfVars (idx.entries.map Prod.snd) idx.nodup_vars ∨
      ∃ (idx' : ChenIdx) (r : Fin idx'.entries.length),
        idx'.weight < idx.weight ∧ idx = idx'.incExp r := by
  by_cases hunit : ∀ p ∈ idx.entries, p.1.val = 1
  · refine Or.inl (ChenIdx.ext (by
      rw [ChenIdx.unitOfVars_entries]
      refine List.ext_getElem (by simp) fun k hk₁ _ ↦ ?_
      simp only [List.getElem_zip, List.getElem_replicate, List.getElem_map]
      exact Prod.ext (PNat.eq (hunit _ (List.getElem_mem hk₁))) rfl))
  · push Not at hunit; rcases hunit with ⟨p, hp, hpne⟩
    obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hp
    have hm1 : 1 < (idx.entries[m]).1.val := by have := p.1.pos; rw [← hget] at this hpne; omega
    let entries' := idx.entries.set m (⟨(idx.entries[m]).1.val - 1, by omega⟩, (idx.entries[m]).2)
    have hnodup' : (entries'.map Prod.snd).Nodup := by
      have hmap : entries'.map Prod.snd = idx.entries.map Prod.snd := by
        rw [List.map_set, show (idx.entries[m]).2 = (idx.entries.map Prod.snd)[m]'(by simp [hm])
          from by simp, List.set_getElem_self]
      exact hmap ▸ idx.nodup_vars
    let idx' : ChenIdx := ⟨entries', hnodup'⟩
    let r : Fin idx'.entries.length := ⟨m, by simp [idx', entries', hm]⟩
    have hinc : idx = idx'.incExp r := by
      ext1; rw [ChenIdx.incExp_entries]
      refine List.ext_getElem (by simp [idx', entries']) fun k _ _ ↦ ?_
      by_cases hkm : k = m
      · subst hkm
        change idx.entries[k] = ((entries'.set k ((entries'[k]'(by simp [entries', hm])).1 + 1,
            (entries'[k]'(by simp [entries', hm])).2))[k]'(by simp [entries', hm]))
        rw [List.getElem_set_self]; dsimp only [entries']; rw [List.getElem_set_self]
        exact Prod.ext (PNat.eq (by rw [PNat.add_coe, PNat.val_ofNat]; dsimp; omega)) rfl
      · simp [idx', entries', r, List.getElem_set_ne (Ne.symm hkm)]
    exact Or.inr ⟨idx', r, by rw [hinc, ChenIdx.incExp_weight]; omega, hinc⟩

private lemma chenIdx_weight_rec {P : ChenIdx → Prop}
    (hunit : ∀ (xs : List ℕ+) (h : xs.Nodup), P (ChenIdx.unitOfVars xs h))
    (hstep : ∀ (idx : ChenIdx) (r : Fin idx.entries.length), P idx → P (idx.incExp r))
    (idx : ChenIdx) : P idx := by
  induction hW : idx.weight using Nat.strong_induction_on generalizing idx with
  | ind W ih =>
    subst hW
    rcases chenIdx_unit_or_exists_decExp idx with hu | ⟨i', r, hwt, hinc⟩
    · rw [hu]; exact hunit _ _
    · rw [hinc]; exact hstep i' r (ih i'.weight hwt i' rfl)

/-- Counit $\varepsilon : \mathbb{Q} F^{\mathrm{Ch}} \to \mathbb{Q}$ (`L1000–1006`), sending $1$
to $1$ and every nonempty Chen fraction to $0$. -/
noncomputable def chenCounit : ChenFractionSpace →ₗ[ℚ] ℚ :=
  chenBasis.constr ℚ fun idx ↦ if idx = ChenIdx.empty then 1 else 0

theorem chenCounit_def :
    chenCounit = chenBasis.constr ℚ fun idx ↦ if idx = ChenIdx.empty then 1 else 0 := by rfl

@[simp, grind =]
theorem chenCounit_chenFrac (idx : ChenIdx) :
    chenCounit (chenFrac idx) = if idx = ChenIdx.empty then 1 else 0 := by
  change (chenBasis.constr ℚ _) (chenBasis idx) = _; rw [Module.Basis.constr_basis]

@[grind =]
theorem chenCounit_one : chenCounit (1 : ChenFractionSpace) = 1 := by
  rw [one_eq_chenFrac_empty, chenCounit_chenFrac]; simp

theorem chenCounit_chenFrac_of_ne_empty {idx : ChenIdx} (h : idx ≠ ChenIdx.empty) :
    chenCounit (chenFrac idx) = 0 := by
  rw [chenCounit_chenFrac, ite_eq_right_iff.mpr fun heq ↦ (h heq).elim]

theorem chenCounit_apply (f : ChenFractionSpace) :
    chenCounit f = (chenBasis.repr f) ChenIdx.empty := by
  conv_lhs => rw [← chenBasis_repr_sum f, map_sum]
  simp_rw [map_smul, smul_eq_mul, chenCounit_chenFrac, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq']
  split_ifs with hmem <;> [rfl; exact (Finsupp.notMem_support_iff.mp hmem).symm]

/-- Connectedness kernel identity $\ker \varepsilon = \bigoplus_{m \ge 1} \mathbb{Q} F_m$
(`L1161`). -/
theorem ker_chenCounit_eq_pos :
    LinearMap.ker chenCounit = ⨆ n : ℕ, chenWeightSubmodule (n + 1) := by
  ext f; rw [LinearMap.mem_ker, chenCounit_apply]; constructor
  · intro h0; rw [← chenBasis_repr_sum f]
    refine Submodule.sum_mem _ fun idx hidx ↦ Submodule.smul_mem _ _ ?_
    have hpos : 0 < idx.weight := Nat.pos_iff_ne_zero.mpr fun hw ↦
      Finsupp.mem_support_iff.mp hidx ((ChenIdx.weight_eq_zero_iff.mp hw) ▸ h0)
    refine Submodule.mem_iSup_of_mem (idx.weight - 1) ?_
    rw [show idx.weight - 1 + 1 = idx.weight by omega]; exact chenFrac_mem_chenWeightSubmodule idx
  · intro hmem
    have hle : (⨆ n : ℕ, chenWeightSubmodule (n + 1)) ≤ LinearMap.ker chenCounit :=
      iSup_le fun n x hx ↦ by
        rw [LinearMap.mem_ker, chenCounit_apply]; by_contra hne'
        have hw := mem_chenWeightSubmodule_iff.mp hx ChenIdx.empty hne'
        rw [ChenIdx.weight_empty] at hw; omega
    exact by simpa [LinearMap.mem_ker, chenCounit_apply] using hle hmem

private lemma chenCounit_chenPartial (k : ℕ) (f : ChenFractionSpace) :
    chenCounit (chenPartial k f) = 0 := by
  conv_lhs => rw [← chenBasis_repr_sum f, map_sum, map_sum]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, chenCounit_apply, mul_eq_zero]; right
  by_contra hne
  have hw := chenBasis_repr_chenPartial_weight_eq k idx ChenIdx.empty hne
  rw [ChenIdx.weight_empty] at hw; omega

private lemma chenCounit_chenDiffDeriv (i j : ℕ) (f : ChenFractionSpace) :
    chenCounit (chenDiffDeriv i j f) = 0 := by
  rw [chenDiffDeriv_apply, map_sub, chenCounit_chenPartial, chenCounit_chenPartial, sub_self]

private noncomputable def chenTripleDiffStep (i j : ℕ) :
    ChenFractionSpace ⊗[ℚ] (ChenFractionSpace ⊗[ℚ] ChenFractionSpace) →ₗ[ℚ]
      ChenFractionSpace ⊗[ℚ] (ChenFractionSpace ⊗[ℚ] ChenFractionSpace) :=
  (chenDiffDeriv i j).rTensor (ChenFractionSpace ⊗[ℚ] ChenFractionSpace) +
    LinearMap.lTensor ChenFractionSpace (chenDiffStep i j)

@[simp]
private lemma chenTripleDiffStep_tmul (i j : ℕ) (a b c : ChenFractionSpace) :
    chenTripleDiffStep i j (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] c)) =
      chenDiffDeriv i j a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] c) +
        (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] chenDiffDeriv i j c) + a ⊗ₜ[ℚ] (chenDiffDeriv i j b ⊗ₜ[ℚ] c)) := by
  simp [chenTripleDiffStep, TensorProduct.tmul_add]

private lemma assoc_rTensor_chenCoprod_diffStep (i j : ℕ)
    (z : ChenFractionSpace ⊗[ℚ] ChenFractionSpace) :
    (TensorProduct.assoc ℚ ChenFractionSpace ChenFractionSpace ChenFractionSpace)
        (LinearMap.rTensor ChenFractionSpace chenCoprod (chenDiffStep i j z)) =
      chenTripleDiffStep i j
        ((TensorProduct.assoc ℚ ChenFractionSpace ChenFractionSpace ChenFractionSpace)
          (LinearMap.rTensor ChenFractionSpace chenCoprod z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [chenDiffStep_tmul, map_add, LinearMap.rTensor_tmul, chenCoprod_chenDiffDeriv_apply]
    induction chenCoprod x using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [chenDiffStep_tmul, TensorProduct.add_tmul, map_add,
        TensorProduct.assoc_tmul, chenTripleDiffStep_tmul]; abel
    | add _ _ ih₁ ih₂ =>
      simp only [map_add, TensorProduct.add_tmul] at ih₁ ih₂ ⊢; rw [← ih₁, ← ih₂]; abel
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private lemma lTensor_chenCoprod_diffStep (i j : ℕ)
    (z : ChenFractionSpace ⊗[ℚ] ChenFractionSpace) :
    LinearMap.lTensor ChenFractionSpace chenCoprod (chenDiffStep i j z) =
      chenTripleDiffStep i j (LinearMap.lTensor ChenFractionSpace chenCoprod z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [chenDiffStep_tmul, map_add, LinearMap.lTensor_tmul, chenCoprod_chenDiffDeriv_apply]
    induction chenCoprod y using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [chenDiffStep_tmul, TensorProduct.tmul_add, chenTripleDiffStep_tmul]; abel
    | add _ _ ih₁ ih₂ =>
      simp only [map_add, TensorProduct.tmul_add] at ih₁ ih₂ ⊢; rw [← ih₁, ← ih₂]; abel
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private lemma chenFrac_unitOfVars_congr {xs₁ xs₂ : List ℕ+}
    (h1 : xs₁.Nodup) (h2 : xs₂.Nodup) (h : xs₁ = xs₂) :
    chenFrac (ChenIdx.unitOfVars xs₁ h1) = chenFrac (ChenIdx.unitOfVars xs₂ h2) := by subst h; rfl

private lemma chenCoprod_coassoc_unit (xs : List ℕ+) (hnodup : xs.Nodup) :
    (↑(TensorProduct.assoc ℚ ChenFractionSpace ChenFractionSpace ChenFractionSpace) ∘ₗ
        LinearMap.rTensor ChenFractionSpace chenCoprod ∘ₗ chenCoprod)
        (chenFrac (ChenIdx.unitOfVars xs hnodup)) =
      (LinearMap.lTensor ChenFractionSpace chenCoprod ∘ₗ chenCoprod)
        (chenFrac (ChenIdx.unitOfVars xs hnodup)) := by
  let U : ∀ (l : List ℕ+), l.Nodup → ChenFractionSpace :=
    fun l hl ↦ chenFrac (ChenIdx.unitOfVars l hl)
  let S (j : ℕ) := hnodup.sublist (List.take_sublist j xs)
  let D (j : ℕ) := hnodup.sublist (List.drop_sublist j xs)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, chenCoprod_chenFrac_unit, map_sum,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, TensorProduct.assoc_tmul]
  have hL :
      (∑ j ∈ Finset.range (xs.length + 1), ∑ l ∈ Finset.range ((xs.take j).length + 1),
          U ((xs.take j).take l) ((S j).sublist (List.take_sublist l _)) ⊗ₜ[ℚ]
            (U ((xs.take j).drop l) ((S j).sublist (List.drop_sublist l _)) ⊗ₜ[ℚ]
              U (xs.drop j) (D j))) =
      ∑ p ∈ (Finset.range (xs.length + 1)).sigma (fun j ↦ Finset.range (j + 1)),
        U (xs.take p.2) (S p.2) ⊗ₜ[ℚ]
          (U ((xs.take p.1).drop p.2) ((S p.1).sublist (List.drop_sublist p.2 _)) ⊗ₜ[ℚ]
            U (xs.drop p.1) (D p.1)) := by
    rw [Finset.sum_sigma', show ((Finset.range (xs.length + 1)).sigma fun j ↦
          Finset.range ((xs.take j).length + 1)) =
        (Finset.range (xs.length + 1)).sigma fun j ↦ Finset.range (j + 1) from by
      ext ⟨j, l⟩; simp only [Finset.mem_sigma, Finset.mem_range, and_congr_right_iff]
      exact fun hj ↦ by rw [List.length_take_of_le (Nat.lt_succ_iff.mp hj)]]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    congr 1; exact chenFrac_unitOfVars_congr _ _ (by rw [List.take_take, min_eq_left
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp).2))])
  have hR :
      (∑ l ∈ Finset.range (xs.length + 1), ∑ m ∈ Finset.range ((xs.drop l).length + 1),
          U (xs.take l) (S l) ⊗ₜ[ℚ]
            (U ((xs.drop l).take m) ((D l).sublist (List.take_sublist m _)) ⊗ₜ[ℚ]
              U ((xs.drop l).drop m) ((D l).sublist (List.drop_sublist m _)))) =
      ∑ q ∈ (Finset.range (xs.length + 1)).sigma (fun l ↦ Finset.range (xs.length - l + 1)),
        U (xs.take q.1) (S q.1) ⊗ₜ[ℚ]
          (U ((xs.take (q.1 + q.2)).drop q.1)
              ((S (q.1 + q.2)).sublist (List.drop_sublist q.1 _)) ⊗ₜ[ℚ]
            U (xs.drop (q.1 + q.2)) (D (q.1 + q.2))) := by
    simp_rw [List.length_drop]; rw [Finset.sum_sigma']
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    congr 2 <;> [exact chenFrac_unitOfVars_congr _ _ List.take_drop;
      exact chenFrac_unitOfVars_congr _ _ List.drop_drop]
  change _ = _; rw [hL, hR]
  refine Finset.sum_bij' (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) (fun q _ ↦ ⟨q.1 + q.2, q.1⟩)
    (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega)
    (fun q hq ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega)
    (fun p hp ↦ Sigma.ext (by simp only [Finset.mem_sigma, Finset.mem_range] at hp; dsimp; omega)
      (heq_of_eq rfl))
    (fun q _ ↦ Sigma.ext rfl (heq_of_eq (by dsimp; omega)))
    (fun p hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      congr 2 <;> exact chenFrac_unitOfVars_congr _ _
        (by rw [show p.2 + (p.1 - p.2) = p.1 by omega]))

/-- Proposition 3.6 (`prop:Deltacoasso`): coassociativity of `chenCoprod`. -/
theorem chenCoprod_coassoc :
    ↑(TensorProduct.assoc ℚ ChenFractionSpace ChenFractionSpace ChenFractionSpace) ∘ₗ
        LinearMap.rTensor ChenFractionSpace chenCoprod ∘ₗ chenCoprod =
      LinearMap.lTensor ChenFractionSpace chenCoprod ∘ₗ chenCoprod := by
  apply chenBasis.ext
  refine chenIdx_weight_rec (P := fun idx ↦
    (TensorProduct.assoc ℚ ChenFractionSpace ChenFractionSpace ChenFractionSpace)
        (LinearMap.rTensor ChenFractionSpace chenCoprod (chenCoprod (chenFrac idx))) =
      LinearMap.lTensor ChenFractionSpace chenCoprod (chenCoprod (chenFrac idx)))
    (fun xs h ↦ chenCoprod_coassoc_unit xs h) fun idx r ih ↦ ?_
  rw [chenCoprod_chenFrac_incExp, map_smul, map_smul, map_smul,
    assoc_rTensor_chenCoprod_diffStep, lTensor_chenCoprod_diffStep, ih]

private lemma chenDiffDeriv_mem_chenWeightSubmodule (i j : ℕ) {m : ℕ} {f : ChenFractionSpace}
    (hf : f ∈ chenWeightSubmodule m) : chenDiffDeriv i j f ∈ chenWeightSubmodule (m + 1) := by
  rw [chenDiffDeriv_apply]
  exact Submodule.sub_mem _ (chenPartial_mem_chenWeightSubmodule i hf)
    (chenPartial_mem_chenWeightSubmodule j hf)

private lemma chenDiffDeriv_preservesPolar (i j : ℕ) : PreservesPolar (chenDiffDeriv i j) := by
  rw [chenDiffDeriv_def]; exact (chenPartial_preservesPolar i).sub (chenPartial_preservesPolar j)

private lemma finset_sum_submodule_le {ι V : Type*} [AddCommMonoid V] [Module ℚ V]
    {s : Finset ι} {f : ι → Submodule ℚ V} {M : Submodule ℚ V} (h : ∀ i ∈ s, f i ≤ M) :
    (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Submodule.add_eq_sup]
    exact sup_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma chenFrac_mem_polar_of_mem_support {U : Set ChenFractionSpace}
    {c : ChenFractionSpace} (hcU : c ∈ polar U) {idx : ChenIdx}
    (hidx : idx ∈ (chenBasis.repr c).support) : chenFrac idx ∈ polar U := by
  intro u hu; rw [chenFractionSpace_isLocal_iff]; intro idx' hidx' idx₂ h2
  change idx' ∈ (chenBasis.repr (chenBasis idx)).support at hidx'
  rw [chenBasis.repr_self] at hidx'
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hidx')]
  exact (chenFractionSpace_isLocal_iff c u).mp (hcU u hu) idx hidx idx₂ h2

private lemma chenFrac_mem_polar_of_varSubset {U : Set ChenFractionSpace}
    {idx idx' : ChenIdx} (hidx : chenFrac idx ∈ polar U)
    (hsub : idx'.varFinset ⊆ idx.varFinset) : chenFrac idx' ∈ polar U := by
  intro u hu; rw [chenFractionSpace_isLocal_iff]; intro a ha b hb
  change a ∈ (chenBasis.repr (chenBasis idx')).support at ha; rw [chenBasis.repr_self] at ha
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset ha)]
  have hmem : idx ∈ (chenBasis.repr (chenBasis idx)).support := by
    rw [chenBasis.repr_self]; exact Finsupp.mem_support_iff.mpr (by simp)
  exact Disjoint.mono_left hsub ((chenFractionSpace_isLocal_iff _ u).mp (hidx u hu) idx hmem b hb)

private noncomputable def gradedPolarTensor (U : Set ChenFractionSpace) (m : ℕ) :
    Submodule ℚ (ChenFractionSpace ⊗[ℚ] ChenFractionSpace) :=
  ∑ pq ∈ Finset.antidiagonal m,
    submoduleLocalTensor ℚ
      (chenWeightSubmodule pq.1 ⊓ polarSubmodule ℚ U)
      (chenWeightSubmodule pq.2 ⊓ polarSubmodule ℚ U)

private lemma tmul_mem_gradedPolarTensor {U : Set ChenFractionSpace} {p q m : ℕ} (hpq : p + q = m)
    {a b : ChenFractionSpace} (ha1 : a ∈ chenWeightSubmodule p) (ha2 : a ∈ polar U)
    (hb1 : b ∈ chenWeightSubmodule q) (hb2 : b ∈ polar U) (hab : IsLocal a b) :
    a ⊗ₜ[ℚ] b ∈ gradedPolarTensor U m :=
  Finset.single_le_sum (f := fun rs : ℕ × ℕ ↦ submoduleLocalTensor ℚ
      (chenWeightSubmodule rs.1 ⊓ polarSubmodule ℚ U)
      (chenWeightSubmodule rs.2 ⊓ polarSubmodule ℚ U))
    (fun _ _ ↦ bot_le) (Finset.mem_antidiagonal (a := (p, q)).mpr hpq)
    (tmul_mem_submoduleLocalTensor ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ hab)

private lemma chenDiffStep_mem_gradedPolarTensor (i j : ℕ) (U : Set ChenFractionSpace) {m : ℕ}
    {z : ChenFractionSpace ⊗[ℚ] ChenFractionSpace} (hz : z ∈ gradedPolarTensor U m) :
    chenDiffStep i j z ∈ gradedPolarTensor U (m + 1) := by
  have hle : gradedPolarTensor U m ≤ (gradedPolarTensor U (m + 1)).comap (chenDiffStep i j) := by
    refine finset_sum_submodule_le fun pq hpq ↦ Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, b, hb, hab, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, chenDiffStep_tmul]
    have hpqm : pq.1 + pq.2 = m := Finset.mem_antidiagonal.mp hpq
    exact Submodule.add_mem _
      (tmul_mem_gradedPolarTensor (by omega) ha.1 ha.2
        (chenDiffDeriv_mem_chenWeightSubmodule i j hb.1)
        (fun u hu ↦ chenDiffDeriv_preservesPolar i j (hb.2 u hu))
        (isLocal_symm (chenDiffDeriv_preservesPolar i j (isLocal_symm hab))))
      (tmul_mem_gradedPolarTensor (by omega)
        (chenDiffDeriv_mem_chenWeightSubmodule i j ha.1)
        (fun u hu ↦ chenDiffDeriv_preservesPolar i j (ha.2 u hu))
        hb.1 hb.2 (chenDiffDeriv_preservesPolar i j hab))
  exact hle hz

private lemma chenCoprod_chenFrac_mem_graded_polar (U : Set ChenFractionSpace) :
    ∀ idx : ChenIdx, chenFrac idx ∈ polar U →
      chenCoprod (chenFrac idx) ∈ gradedPolarTensor U idx.weight :=
  chenIdx_weight_rec
    (fun xs hnodup hxsU ↦ by
      rw [chenCoprod_chenFrac_unit, ChenIdx.unitOfVars_weight]
      refine Submodule.sum_mem _ fun j hj ↦ ?_
      have hj_le : j ≤ xs.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      let uL := ChenIdx.unitOfVars (xs.take j) (hnodup.sublist (List.take_sublist j xs))
      let uR := ChenIdx.unitOfVars (xs.drop j) (hnodup.sublist (List.drop_sublist j xs))
      have hsub : ∀ {l : List ℕ+} (hs : l.Sublist xs) (hl : l.Nodup),
          chenFrac (ChenIdx.unitOfVars l hl) ∈ polar U := fun hs _ ↦
        chenFrac_mem_polar_of_varSubset hxsU fun v hv ↦ by
          rw [ChenIdx.unitOfVars_varFinset, List.mem_toFinset] at hv; simp [hs.subset hv]
      have hloc : IsLocal (chenFrac uL) (chenFrac uR) := by
        rw [chenFrac_isLocal_iff, ChenIdx.unitOfVars_varFinset, ChenIdx.unitOfVars_varFinset,
          Finset.disjoint_left]
        intro v hvL hvR
        have hcat : (xs.take j ++ xs.drop j).Nodup := by rw [List.take_append_drop]; exact hnodup
        exact (List.nodup_append.mp hcat).2.2 v
          (List.mem_toFinset.mp hvL) v (List.mem_toFinset.mp hvR) rfl
      refine tmul_mem_gradedPolarTensor (show j + (xs.length - j) = xs.length by omega)
        (by convert chenFrac_mem_chenWeightSubmodule uL; simp [uL, List.length_take_of_le hj_le])
        (hsub (List.take_sublist j xs) _)
        (by convert chenFrac_mem_chenWeightSubmodule uR; simp [uR, List.length_drop])
        (hsub (List.drop_sublist j xs) _) hloc)
    (fun idx' r ih hincU ↦ by
      rw [chenCoprod_chenFrac_incExp, ChenIdx.incExp_weight]
      exact Submodule.smul_mem _ _ (chenDiffStep_mem_gradedPolarTensor _ _ U
        (ih (chenFrac_mem_polar_of_varSubset hincU (by rw [ChenIdx.incExp_varFinset])))))

/-- Graded polar compatibility (`eq:cograde`, `L1131–1156`):
$\Delta^{\mathrm{Ch}}(\mathbb{Q} F_n \cap U^\top) \subseteq
\bigoplus_{p + q = n} (\mathbb{Q} F_p \cap U^\top) \otimes_\top (\mathbb{Q} F_q \cap U^\top)$. -/
theorem chenCoprod_mem_graded_polarLocalTensor (U : Set ChenFractionSpace) (n : ℕ)
    {c : ChenFractionSpace} (hc : c ∈ chenWeightSubmodule n) (hcU : c ∈ polar U) :
    chenCoprod c ∈ ∑ pq ∈ Finset.antidiagonal n,
      submoduleLocalTensor ℚ
        (chenWeightSubmodule pq.1 ⊓ polarSubmodule ℚ U)
        (chenWeightSubmodule pq.2 ⊓ polarSubmodule ℚ U) := by
  rw [← chenBasis_repr_sum c, map_sum]; simp_rw [map_smul]
  refine Submodule.sum_mem _ fun idx hidx ↦ Submodule.smul_mem _ _ ?_
  rw [← mem_chenWeightSubmodule_iff.mp hc idx (Finsupp.mem_support_iff.mp hidx)]
  exact chenCoprod_chenFrac_mem_graded_polar U _ (chenFrac_mem_polar_of_mem_support hcU hidx)

/-- Polar compatibility (`L1051–1057`):
$\Delta^{\mathrm{Ch}}(U^\top) \subseteq U^\top \otimes_\top U^\top$. -/
theorem chenCoprod_mem_polarLocalTensor (U : Set ChenFractionSpace) {c : ChenFractionSpace}
    (hcU : c ∈ polar U) : chenCoprod c ∈ polarLocalTensor ℚ U := by
  rw [← chenBasis_repr_sum c, map_sum]; simp_rw [map_smul]
  refine Submodule.sum_mem _ fun idx hidx ↦ Submodule.smul_mem _ _ ?_
  have hle : gradedPolarTensor U idx.weight ≤ polarLocalTensor ℚ U :=
    finset_sum_submodule_le fun _ _ ↦ Submodule.span_mono fun _ ⟨a, ha, b, hb, hab, ht⟩ ↦
      ⟨a, b, ha.2, hb.2, hab, ht⟩
  exact hle (chenCoprod_chenFrac_mem_graded_polar U _
    (chenFrac_mem_polar_of_mem_support hcU hidx))

private lemma rTensor_chenCounit_chenDiffStep (i j : ℕ)
    (z : ChenFractionSpace ⊗[ℚ] ChenFractionSpace) :
    LinearMap.rTensor ChenFractionSpace chenCounit (chenDiffStep i j z) =
      LinearMap.lTensor ℚ (chenDiffDeriv i j)
        (LinearMap.rTensor ChenFractionSpace chenCounit z) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ =>
    simp only [chenDiffStep_tmul, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      chenCounit_chenDiffDeriv, TensorProduct.zero_tmul, add_zero]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private lemma lTensor_chenCounit_chenDiffStep (i j : ℕ)
    (z : ChenFractionSpace ⊗[ℚ] ChenFractionSpace) :
    LinearMap.lTensor ChenFractionSpace chenCounit (chenDiffStep i j z) =
      LinearMap.rTensor ℚ (chenDiffDeriv i j)
        (LinearMap.lTensor ChenFractionSpace chenCounit z) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ =>
    simp only [chenDiffStep_tmul, map_add, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
      chenCounit_chenDiffDeriv, TensorProduct.tmul_zero, zero_add]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private lemma chenIdx_unitOfVars_eq_empty {xs : List ℕ+} (hnodup : xs.Nodup) (h : xs = []) :
    ChenIdx.unitOfVars xs hnodup = ChenIdx.empty := by
  subst h; ext1; simp [ChenIdx.unitOfVars_def]

/-- Right counit identity $(\varepsilon \otimes \mathrm{id}) \circ \Delta^{\mathrm{Ch}} =
1 \otimes \mathrm{id}$ (`L1059–1063`). -/
theorem rTensor_chenCounit_comp_chenCoprod :
    LinearMap.rTensor ChenFractionSpace chenCounit ∘ₗ chenCoprod =
      (TensorProduct.mk ℚ ℚ ChenFractionSpace) 1 := by
  apply chenBasis.ext
  refine chenIdx_weight_rec (P := fun idx ↦
    LinearMap.rTensor ChenFractionSpace chenCounit (chenCoprod (chenFrac idx)) =
      (1 : ℚ) ⊗ₜ[ℚ] chenFrac idx) (fun xs h ↦ ?_) fun idx r ih ↦ ?_
  · rw [chenCoprod_chenFrac_unit, map_sum]
    refine (Finset.sum_eq_single 0 (fun j hj hj0 ↦ ?_)
      (fun hnot ↦ (hnot (Finset.mem_range.mpr (Nat.succ_pos _))).elim)).trans ?_
    · have hne : ChenIdx.unitOfVars (xs.take j) (h.sublist (List.take_sublist j xs)) ≠
          ChenIdx.empty := fun heq ↦ by
        have hlen := congrArg ChenIdx.depth heq
        rw [ChenIdx.unitOfVars_depth, List.length_take_of_le (Nat.lt_succ_iff.mp
          (Finset.mem_range.mp hj)), ChenIdx.depth_empty] at hlen; exact hj0 hlen
      simp [LinearMap.rTensor_tmul, chenCounit_chenFrac_of_ne_empty hne]
    · simp [LinearMap.rTensor_tmul, chenIdx_unitOfVars_eq_empty _ rfl]
  · rw [chenCoprod_chenFrac_incExp, map_smul, rTensor_chenCounit_chenDiffStep, ih,
      LinearMap.lTensor_tmul, chenDiffDeriv_chenFrac_step, TensorProduct.tmul_smul, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (idx.entries[r]).1.ne_zero), one_smul]

/-- Left counit identity $(\mathrm{id} \otimes \varepsilon) \circ \Delta^{\mathrm{Ch}} =
\mathrm{id} \otimes 1$ (`L1059–1063`). -/
theorem lTensor_chenCounit_comp_chenCoprod :
    LinearMap.lTensor ChenFractionSpace chenCounit ∘ₗ chenCoprod =
      (TensorProduct.mk ℚ ChenFractionSpace ℚ).flip 1 := by
  apply chenBasis.ext
  refine chenIdx_weight_rec (P := fun idx ↦
    LinearMap.lTensor ChenFractionSpace chenCounit (chenCoprod (chenFrac idx)) =
      chenFrac idx ⊗ₜ[ℚ] (1 : ℚ)) (fun xs h ↦ ?_) fun idx r ih ↦ ?_
  · rw [chenCoprod_chenFrac_unit, map_sum]
    refine (Finset.sum_eq_single xs.length (fun j hj hjk ↦ ?_)
      (fun hnot ↦ (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim)).trans ?_
    · have hne : ChenIdx.unitOfVars (xs.drop j) (h.sublist (List.drop_sublist j xs)) ≠
          ChenIdx.empty := fun heq ↦ by
        have hlen := congrArg ChenIdx.depth heq
        simp only [ChenIdx.unitOfVars_depth, List.length_drop, ChenIdx.depth_empty] at hlen
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); exact hjk (by omega)
      simp [LinearMap.lTensor_tmul, chenCounit_chenFrac_of_ne_empty hne]
    · simp only [LinearMap.lTensor_tmul]
      rw [chenIdx_unitOfVars_eq_empty _ List.drop_length, chenCounit_chenFrac,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      congr 1; exact chenFrac_unitOfVars_congr _ _ List.take_length
  · rw [chenCoprod_chenFrac_incExp, map_smul, lTensor_chenCounit_chenDiffStep, ih,
      LinearMap.rTensor_tmul, chenDiffDeriv_chenFrac_step, TensorProduct.smul_tmul', smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (idx.entries[r]).1.ne_zero), one_smul]

/-- Standalone `LocalityCoalgebra` structure on `ChenFractionSpace` (used to state
Proposition 3.6 prior to the bialgebra instance). -/
@[instance_reducible]
noncomputable def chenLocalityCoalgebra : LocalityCoalgebra ℚ ChenFractionSpace where
  toLocalityModule := chenLocalityModule
  comul := chenCoprod
  counit := chenCounit
  comul_mem_polarLocalTensor := chenCoprod_mem_polarLocalTensor
  coassoc := chenCoprod_coassoc
  rTensor_counit_comp_comul := rTensor_chenCounit_comp_chenCoprod
  lTensor_counit_comp_comul := lTensor_chenCounit_comp_chenCoprod

/-- Proposition 3.6 (`prop:Deltacoasso` / `lem:localitycounitalcoalg`):
$(\mathbb{Q} F^{\mathrm{Ch}}, \top, \Delta^{\mathrm{Ch}}, \varepsilon, \{\partial_i\}_i)$
is a locality multi-differential coalgebra. -/
theorem chenFractionSpace_localityMultiDiffCoalgebra :
    let _ : LocalityCoalgebra ℚ ChenFractionSpace := chenLocalityCoalgebra
    Nonempty (LocalityMultiDiffCoalgebra ℚ ChenFractionSpace ℕ) :=
  let _ : LocalityCoalgebra ℚ ChenFractionSpace := chenLocalityCoalgebra
  ⟨{ toLocalityMultiDiffModule :=
       instLocalityMultiDiffAlgebraChenFractionSpace.toLocalityMultiDiffModule
     deriv_isLocalityCoderivation := fun i ↦
       ⟨chenPartial_preservesPolar i, chenCoprod_comp_chenPartial i⟩ }⟩

/-! ### Part 4: Multiplicativity of `chenCoprod` on Local Pairs (`lem:Deltahomomorphism`) -/

private lemma tensorMap_injective_of_inj {U V : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] (f : U →ₗ[ℚ] V) (hf : Function.Injective f) :
    Function.Injective (TensorProduct.map f f) :=
  have := Module.Free.of_divisionRing ℚ U; have := Module.Flat.of_free (R := ℚ) (M := U)
  have := Module.Free.of_divisionRing ℚ V; have := Module.Flat.of_free (R := ℚ) (M := V)
  TensorProduct.map_injective_of_flat_flat f f hf hf

private lemma tensorMap_listTensorLmul {E : Type*} [Semiring E] [Algebra ℚ E]
    (ι : ChenFractionSpace →ₗ[ℚ] E)
    (hι_mul : ∀ {a b : ChenFractionSpace} (hab : IsLocal a b), ι (lmul a b hab) = ι a * ι b)
    (hι_one : ι 1 = 1) (s t : List (ChenFractionSpace × ChenFractionSpace))
    (hloc : ∀ p ∈ s, ∀ q ∈ t, IsLocal p.1 q.1 ∧ IsLocal p.2 q.2) :
    TensorProduct.map ι ι (listTensorLmul s t hloc) =
      TensorProduct.map ι ι (s.map fun p ↦ p.1 ⊗ₜ[ℚ] p.2).sum *
        TensorProduct.map ι ι (t.map fun q ↦ q.1 ⊗ₜ[ℚ] q.2).sum := by
  let _ : LocalityAlgebra ℚ E := fullLocalityAlgebra ℚ E
  let f : LocalityAlgHom ℚ ChenFractionSpace E :=
    { toLinearMap := ι, map_isLocal' := fun _ ↦ trivial, map_lmul' := hι_mul, map_one' := hι_one }
  change TensorProduct.map f.toLinearMap f.toLinearMap (listTensorLmul s t hloc) = _
  rw [f.map_listTensorLmul s t hloc, fullLocalityAlgebra_listTensorLmul]
  simp only [List.map_map, Function.comp_def, map_list_sum, TensorProduct.map_tmul]; rfl

/-- Canonical embedding of `ChenFractionSpace ⊗[ℚ] ChenFractionSpace` into
`ChenRatFunc ⊗[ℚ] ChenRatFunc`. -/
noncomputable def coeChenTensor :
    ChenFractionSpace ⊗[ℚ] ChenFractionSpace →ₗ[ℚ] ChenRatFunc ⊗[ℚ] ChenRatFunc :=
  TensorProduct.map ChenFractionSpace.subtype ChenFractionSpace.subtype

theorem coeChenTensor_def :
    coeChenTensor =
      TensorProduct.map ChenFractionSpace.subtype ChenFractionSpace.subtype := by rfl

@[simp]
theorem coeChenTensor_tmul (a b : ChenFractionSpace) :
    coeChenTensor (a ⊗ₜ[ℚ] b) = (a : ChenRatFunc) ⊗ₜ[ℚ] (b : ChenRatFunc) := by rfl

theorem coeChenTensor_injective : Function.Injective coeChenTensor :=
  tensorMap_injective_of_inj ChenFractionSpace.subtype Subtype.val_injective

theorem coeChenTensor_listTensorLmul (s t : List (ChenFractionSpace × ChenFractionSpace))
    (hloc : ∀ p ∈ s, ∀ q ∈ t, IsLocal p.1 q.1 ∧ IsLocal p.2 q.2) :
    coeChenTensor (listTensorLmul s t hloc) =
      coeChenTensor (s.map fun p ↦ p.1 ⊗ₜ[ℚ] p.2).sum *
        coeChenTensor (t.map fun q ↦ q.1 ⊗ₜ[ℚ] q.2).sum :=
  tensorMap_listTensorLmul ChenFractionSpace.subtype coe_lmul_chenFractionSpace
    coe_one_chenFractionSpace s t hloc

private noncomputable def ratFuncPartial (k : ℕ) : ChenRatFunc →ₗ[ℚ] ChenRatFunc :=
  if hk : 0 < k then (ratFuncNegPDeriv ⟨k, hk⟩).toLinearMap else 0

private lemma ratFuncPartial_coe (k : ℕ) (f : ChenFractionSpace) :
    ((chenPartial k f : ChenFractionSpace) : ChenRatFunc) = ratFuncPartial k f := by
  by_cases hk : 0 < k
  · simp [ratFuncPartial, hk, coe_chenPartial_pos hk]
  · simp [ratFuncPartial, Nat.eq_zero_of_not_pos hk]

private lemma ratFuncPartial_mul (k : ℕ) (x y : ChenRatFunc) :
    ratFuncPartial k (x * y) = ratFuncPartial k x * y + x * ratFuncPartial k y := by
  by_cases hk : 0 < k
  · simp only [ratFuncPartial, hk, ↓reduceDIte]
    change (ratFuncNegPDeriv ⟨k, hk⟩) (x * y) =
      (ratFuncNegPDeriv ⟨k, hk⟩) x * y + x * (ratFuncNegPDeriv ⟨k, hk⟩) y
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  · simp [ratFuncPartial, hk]

private noncomputable def ratFuncDiffDeriv (i j : ℕ) : ChenRatFunc →ₗ[ℚ] ChenRatFunc :=
  ratFuncPartial i - ratFuncPartial j

private lemma ratFuncDiffDeriv_coe (i j : ℕ) (f : ChenFractionSpace) :
    ((chenDiffDeriv i j f : ChenFractionSpace) : ChenRatFunc) = ratFuncDiffDeriv i j f := by
  rw [chenDiffDeriv_apply, Submodule.coe_sub, ratFuncDiffDeriv, LinearMap.sub_apply,
    ratFuncPartial_coe, ratFuncPartial_coe]

private lemma ratFuncDiffDeriv_mul (i j : ℕ) (x y : ChenRatFunc) :
    ratFuncDiffDeriv i j (x * y) = ratFuncDiffDeriv i j x * y + x * ratFuncDiffDeriv i j y := by
  simp only [ratFuncDiffDeriv, LinearMap.sub_apply, ratFuncPartial_mul]; ring

private noncomputable def ratFuncDiffStep (i j : ℕ) :
    ChenRatFunc ⊗[ℚ] ChenRatFunc →ₗ[ℚ] ChenRatFunc ⊗[ℚ] ChenRatFunc :=
  (ratFuncDiffDeriv i j).lTensor ChenRatFunc + (ratFuncDiffDeriv i j).rTensor ChenRatFunc

private lemma coeChenTensor_chenDiffStep (i j : ℕ)
    (z : ChenFractionSpace ⊗[ℚ] ChenFractionSpace) :
    coeChenTensor (chenDiffStep i j z) = ratFuncDiffStep i j (coeChenTensor z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [chenDiffStep_tmul, map_add, coeChenTensor_tmul, ratFuncDiffDeriv_coe,
      ratFuncDiffStep, LinearMap.add_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

private lemma ratFuncDiffStep_mul (i j : ℕ) (U V : ChenRatFunc ⊗[ℚ] ChenRatFunc) :
    ratFuncDiffStep i j (U * V) = ratFuncDiffStep i j U * V + U * ratFuncDiffStep i j V := by
  induction U using TensorProduct.inductionOn with
  | tmul a₁ a₂ =>
    induction V using TensorProduct.inductionOn with
    | tmul b₁ b₂ =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, ratFuncDiffStep, LinearMap.add_apply,
        LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, ratFuncDiffDeriv_mul,
        TensorProduct.tmul_add, TensorProduct.add_tmul, add_mul, mul_add]; abel
    | add _ _ ih₁ ih₂ => simp only [mul_add, map_add, ih₁, ih₂]; abel
  | add _ _ ih₁ ih₂ => simp only [add_mul, map_add, ih₁, ih₂]; abel

private lemma chenIdx_eq_unitOfVars_of_weight_eq_depth {idx : ChenIdx}
    (h : idx.weight = idx.depth) :
    idx = ChenIdx.unitOfVars (idx.entries.map Prod.snd) idx.nodup_vars := by
  have hge : ∀ l : List (ℕ+ × ℕ+), l.length ≤ (l.map fun p ↦ p.1.val).sum := fun l ↦ by
    induction l with | nil => exact le_rfl | cons p rest ih =>
      have := p.1.pos; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have hall : ∀ l : List (ℕ+ × ℕ+), (l.map fun p ↦ p.1.val).sum = l.length →
      ∀ p ∈ l, p.1.val = 1 := fun l ↦ by
    induction l with | nil => simp | cons p rest ih =>
      intro hs q hq; have hgr := hge rest; have hp := p.1.pos
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hs
      rcases List.mem_cons.mp hq with rfl | hrest <;> [omega; exact ih (by omega) q hrest]
  have h1 := hall idx.entries h
  ext1; rw [ChenIdx.unitOfVars_entries]
  refine List.ext_getElem (by simp) fun k hk₁ _ ↦ ?_
  simp only [List.getElem_zip, List.getElem_replicate, List.getElem_map]
  exact Prod.ext (PNat.eq (h1 _ (List.getElem_mem hk₁))) rfl

private lemma list_range_sum_eq {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with | zero => simp | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, Finset.sum_range_succ]

private noncomputable def phiSub : ChenFractionSpace →ₗ[ℚ] InfWordShuffleAlgebra :=
  DistinctWordSpace.subtype.comp phiLinearEquiv.toLinearMap

private noncomputable def phiSubTensor :
    ChenFractionSpace ⊗[ℚ] ChenFractionSpace →ₗ[ℚ]
      InfWordShuffleAlgebra ⊗[ℚ] InfWordShuffleAlgebra :=
  TensorProduct.map phiSub phiSub

private lemma phiSub_chenFrac (idx : ChenIdx) : phiSub (chenFrac idx) =
    InfWordShuffleAlgebra.singleWord (wordOfChenIdx idx) 1 := by simp [phiSub]

private lemma phiSub_lmul {a b : ChenFractionSpace} (hab : IsLocal a b) :
    phiSub (lmul a b hab) = phiSub a * phiSub b := by
  simp only [phiSub, LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe,
    ← phiLocalityAlgEquiv_apply]
  rw [← phiLocalityAlgEquiv.coe_toLocalityAlgHom, ← phiLocalityAlgEquiv.coe_toLocalityAlgHom,
    ← phiLocalityAlgEquiv.coe_toLocalityAlgHom, phiLocalityAlgEquiv.toLocalityAlgHom.map_lmul hab,
    coe_lmul_distinctWordSpace]

private lemma phiSub_one : phiSub 1 = 1 := by
  rw [one_eq_chenFrac_empty, phiSub_chenFrac, wordOfChenIdx_empty,
    InfWordShuffleAlgebra.singleWord_one_one]

private lemma phiSubTensor_chenCoprod_unit (xs : List ℕ+) (hnodup : xs.Nodup) :
    phiSubTensor (chenCoprod (chenFrac (ChenIdx.unitOfVars xs hnodup))) =
      infWordDeconcat (phiSub (chenFrac (ChenIdx.unitOfVars xs hnodup))) := by
  rw [chenCoprod_chenFrac_unit, map_sum, ← list_range_sum_eq]
  simp only [phiSubTensor, TensorProduct.map_tmul, phiSub_chenFrac, ChenIdx.unitOfVars_def]
  exact (infWordDeconcat_unitExp xs hnodup).symm

private lemma coeChenTensor_chenCoprod_lmul_unit (xs₁ xs₂ : List ℕ+)
    (h₁ : xs₁.Nodup) (h₂ : xs₂.Nodup)
    (hloc : IsLocal (chenFrac (ChenIdx.unitOfVars xs₁ h₁))
      (chenFrac (ChenIdx.unitOfVars xs₂ h₂))) :
    coeChenTensor (chenCoprod (lmul (chenFrac (ChenIdx.unitOfVars xs₁ h₁))
        (chenFrac (ChenIdx.unitOfVars xs₂ h₂)) hloc)) =
      coeChenTensor (chenCoprod (chenFrac (ChenIdx.unitOfVars xs₁ h₁))) *
        coeChenTensor (chenCoprod (chenFrac (ChenIdx.unitOfVars xs₂ h₂))) := by
  let u₁ := ChenIdx.unitOfVars xs₁ h₁; let u₂ := ChenIdx.unitOfVars xs₂ h₂
  have hdisj : Disjoint u₁.varFinset u₂.varFinset := (chenFrac_isLocal_iff u₁ u₂).mp hloc
  have hdisj_xs : Disjoint xs₁.toFinset xs₂.toFinset := by simpa [u₁, u₂] using hdisj
  let mkL := fun (xs : List ℕ+) (h : xs.Nodup) ↦ (List.range (xs.length + 1)).map fun j ↦
    (chenFrac (ChenIdx.unitOfVars (xs.take j) (h.sublist (List.take_sublist j xs))),
     chenFrac (ChenIdx.unitOfVars (xs.drop j) (h.sublist (List.drop_sublist j xs))))
  let s₁ := mkL xs₁ h₁; let s₂ := mkL xs₂ h₂
  have hs : ∀ (xs : List ℕ+) (h : xs.Nodup),
      chenCoprod (chenFrac (ChenIdx.unitOfVars xs h)) =
        ((mkL xs h).map fun p ↦ p.1 ⊗ₜ[ℚ] p.2).sum := fun xs h ↦ by
    rw [chenCoprod_chenFrac_unit, ← list_range_sum_eq]; simp [mkL, Function.comp_def]
  have hsub : ∀ {a b : List ℕ+}, a.Sublist b → a.toFinset ⊆ b.toFinset :=
    fun hs _ hv ↦ List.mem_toFinset.mpr (hs.subset (List.mem_toFinset.mp hv))
  have hloc₁₂ : ∀ p ∈ s₁, ∀ q ∈ s₂, IsLocal p.1 q.1 ∧ IsLocal p.2 q.2 := by
    rintro _ hp _ hq
    rcases List.mem_map.mp hp with ⟨j₁, _, rfl⟩; rcases List.mem_map.mp hq with ⟨j₂, _, rfl⟩
    simp only [chenFrac_isLocal_iff, ChenIdx.unitOfVars_varFinset]
    exact ⟨hdisj_xs.mono (hsub (List.take_sublist j₁ xs₁)) (hsub (List.take_sublist j₂ xs₂)),
      hdisj_xs.mono (hsub (List.drop_sublist j₁ xs₁)) (hsub (List.drop_sublist j₂ xs₂))⟩
  let prod := lmul (chenFrac u₁) (chenFrac u₂) hloc
  have hprod_unit : phiSubTensor (chenCoprod prod) = infWordDeconcat (phiSub prod) := by
    conv_lhs => rw [← chenBasis_repr_sum prod]
    conv_rhs => rw [← chenBasis_repr_sum prod]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun idx' hidx' ↦ congrArg (_ • ·) ?_
    have hpeq : prod = ⟨chenEval u₁ * chenEval u₂, chenEval_mul_mem_chenFractionSpace hdisj⟩ :=
      Subtype.ext (by rw [coe_lmul_chenFractionSpace, coe_chenFrac, coe_chenFrac])
    have hsupp :=
      chenEval_mul_support_varFinset_weight hdisj (hpeq ▸ Finsupp.mem_support_iff.mp hidx')
    have hwt_dp : idx'.weight = idx'.depth := by
      have hcard : idx'.varFinset.card = idx'.depth :=
        (List.toFinset_card_of_nodup idx'.nodup_vars).trans (List.length_map _)
      rw [hsupp.2, ChenIdx.unitOfVars_weight, ChenIdx.unitOfVars_weight,
        ← List.toFinset_card_of_nodup h₁, ← List.toFinset_card_of_nodup h₂,
        ← ChenIdx.unitOfVars_varFinset xs₁ h₁, ← ChenIdx.unitOfVars_varFinset xs₂ h₂,
        ← Finset.card_union_of_disjoint hdisj, ← hsupp.1, hcard]
    rw [chenIdx_eq_unitOfVars_of_weight_eq_depth hwt_dp]
    exact phiSubTensor_chenCoprod_unit _ idx'.nodup_vars
  have hphi_eq : phiSubTensor (chenCoprod prod) = phiSubTensor (listTensorLmul s₁ s₂ hloc₁₂) := by
    rw [hprod_unit, phiSub_lmul, infWordDeconcat_mul, ← phiSubTensor_chenCoprod_unit xs₁ h₁,
      ← phiSubTensor_chenCoprod_unit xs₂ h₂, hs xs₁ h₁, hs xs₂ h₂]
    exact (tensorMap_listTensorLmul phiSub phiSub_lmul phiSub_one s₁ s₂ hloc₁₂).symm
  rw [tensorMap_injective_of_inj phiSub (Subtype.val_injective.comp phiLinearEquiv.injective)
    hphi_eq, coeChenTensor_listTensorLmul s₁ s₂ hloc₁₂, ← hs xs₁ h₁, ← hs xs₂ h₂]

private lemma coeChenTensor_chenCoprod_lmul_incExp_left {idx₁ idx₁' idx₂ : ChenIdx}
    (r : Fin idx₁'.entries.length) (hinc : idx₁ = idx₁'.incExp r)
    (hloc : IsLocal (chenFrac idx₁) (chenFrac idx₂))
    (hloc' : IsLocal (chenFrac idx₁') (chenFrac idx₂))
    (ih : coeChenTensor (chenCoprod (lmul (chenFrac idx₁') (chenFrac idx₂) hloc')) =
      coeChenTensor (chenCoprod (chenFrac idx₁')) * coeChenTensor (chenCoprod (chenFrac idx₂))) :
    coeChenTensor (chenCoprod (lmul (chenFrac idx₁) (chenFrac idx₂) hloc)) =
      coeChenTensor (chenCoprod (chenFrac idx₁)) *
        coeChenTensor (chenCoprod (chenFrac idx₂)) := by
  let i := (idx₁'.entries[r]).2.val
  let j := if h : 0 < r.val then (idx₁'.entries[r.val - 1]).2.val else 0
  let c : ℚ := ((idx₁'.entries[r]).1.val : ℚ)⁻¹
  have hdisj' := (chenFrac_isLocal_iff idx₁' idx₂).mp hloc'
  have hpi : chenPartial i (chenFrac idx₂) = 0 := chenPartial_chenFrac_of_notMem <|
    Finset.disjoint_left.mp hdisj'
      (ChenIdx.mem_varFinset_iff.mpr (List.mem_map_of_mem (List.getElem_mem r.isLt)))
  have hpj : chenPartial j (chenFrac idx₂) = 0 := by
    by_cases hr : 0 < r.val
    · simpa [j, hr] using chenPartial_chenFrac_of_notMem <| Finset.disjoint_left.mp hdisj'
        (ChenIdx.mem_varFinset_iff.mpr (List.mem_map_of_mem (List.getElem_mem (by omega))))
    · simp [j, hr]
  have hd₂ : chenDiffDeriv i j (chenFrac idx₂) = 0 := by
    rw [chenDiffDeriv_apply, hpi, hpj, sub_zero]
  have hstep₂ : ratFuncDiffStep i j (coeChenTensor (chenCoprod (chenFrac idx₂))) = 0 := by
    rw [← coeChenTensor_chenDiffStep, ← chenCoprod_chenDiffDeriv_apply, hd₂, map_zero, map_zero]
  have hfrac₁ : chenFrac idx₁ = c • chenDiffDeriv i j (chenFrac idx₁') := by
    rw [hinc, chenDiffDeriv_chenFrac_step idx₁' r, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (idx₁'.entries[r]).1.ne_zero), one_smul]
  have hmul_eq : lmul (chenFrac idx₁) (chenFrac idx₂) hloc =
      c • chenDiffDeriv i j (lmul (chenFrac idx₁') (chenFrac idx₂) hloc') := Subtype.ext <| by
    rw [coe_lmul_chenFractionSpace, Submodule.coe_smul_of_tower, ratFuncDiffDeriv_coe,
      coe_lmul_chenFractionSpace, ratFuncDiffDeriv_mul, ← ratFuncDiffDeriv_coe,
      ← ratFuncDiffDeriv_coe, hd₂, Submodule.coe_zero, mul_zero, add_zero, ← smul_mul_assoc,
      ← Submodule.coe_smul_of_tower, ← hfrac₁]
  rw [hmul_eq, map_smul, map_smul, chenCoprod_chenDiffDeriv_apply, coeChenTensor_chenDiffStep, ih,
    ratFuncDiffStep_mul, hstep₂, mul_zero, add_zero, ← smul_mul_assoc,
    ← coeChenTensor_chenDiffStep, ← chenCoprod_chenDiffDeriv_apply, ← map_smul, ← map_smul,
    ← hfrac₁]

private lemma coeChenTensor_chenCoprod_lmul_basis {idx₁ idx₂ : ChenIdx}
    (hloc : IsLocal (chenFrac idx₁) (chenFrac idx₂)) :
    coeChenTensor (chenCoprod (lmul (chenFrac idx₁) (chenFrac idx₂) hloc)) =
      coeChenTensor (chenCoprod (chenFrac idx₁)) *
        coeChenTensor (chenCoprod (chenFrac idx₂)) := by
  induction hW : idx₁.weight + idx₂.weight using Nat.strong_induction_on
      generalizing idx₁ idx₂ with
  | ind W ih =>
    subst hW
    rcases chenIdx_unit_or_exists_decExp idx₁ with h1 | ⟨idx₁', r₁, hwt₁, hinc₁⟩
    · rcases chenIdx_unit_or_exists_decExp idx₂ with h2 | ⟨idx₂', r₂, hwt₂, hinc₂⟩
      · have hu_loc : IsLocal (chenFrac (ChenIdx.unitOfVars _ idx₁.nodup_vars))
            (chenFrac (ChenIdx.unitOfVars _ idx₂.nodup_vars)) := by rwa [← h1, ← h2]
        rw [show lmul (chenFrac idx₁) (chenFrac idx₂) hloc = lmul (chenFrac _) (chenFrac _) hu_loc
          from Subtype.ext (by simp only [coe_lmul_chenFractionSpace]; rw [← h1, ← h2]),
          coeChenTensor_chenCoprod_lmul_unit _ _ _ _ hu_loc]
        congr 2 <;> [exact congrArg (fun x ↦ chenCoprod (chenFrac x)) h1.symm;
          exact congrArg (fun x ↦ chenCoprod (chenFrac x)) h2.symm]
      · have hloc' : IsLocal (chenFrac idx₂') (chenFrac idx₁) := by
          rw [chenFrac_isLocal_iff]; have hd := ((chenFrac_isLocal_iff idx₁ idx₂).mp hloc).symm
          rwa [hinc₂, ChenIdx.incExp_varFinset] at hd
        have hstep := coeChenTensor_chenCoprod_lmul_incExp_left r₂ hinc₂ (isLocal_symm hloc) hloc'
          (ih (idx₂'.weight + idx₁.weight) (by omega) hloc' rfl)
        rw [lmul_comm] at hstep; simpa only [mul_comm] using hstep
    · have hloc' : IsLocal (chenFrac idx₁') (chenFrac idx₂) := by
        rw [chenFrac_isLocal_iff]; have hd := (chenFrac_isLocal_iff idx₁ idx₂).mp hloc
        rwa [hinc₁, ChenIdx.incExp_varFinset] at hd
      exact coeChenTensor_chenCoprod_lmul_incExp_left r₁ hinc₁ hloc hloc'
        (ih (idx₁'.weight + idx₂.weight) (by omega) hloc' rfl)

private lemma linearMap_lmul_eq_mul {A : Type*} [CommSemiring A] [Algebra ℚ A]
    (L : ChenFractionSpace →ₗ[ℚ] A)
    (hbasis : ∀ (idx₁ idx₂ : ChenIdx) (h : IsLocal (chenFrac idx₁) (chenFrac idx₂)),
      L (lmul (chenFrac idx₁) (chenFrac idx₂) h) = L (chenFrac idx₁) * L (chenFrac idx₂))
    {f g : ChenFractionSpace} (hfg : IsLocal f g) : L (lmul f g hfg) = L f * L g := by
  have hmul : lmul f g hfg =
      ∑ idx₁ ∈ (chenBasis.repr f).support, ∑ idx₂ ∈ (chenBasis.repr g).support,
        if hd : Disjoint idx₁.varFinset idx₂.varFinset then
          ((chenBasis.repr f) idx₁ * (chenBasis.repr g) idx₂) •
            lmul (chenFrac idx₁) (chenFrac idx₂) ((chenFrac_isLocal_iff idx₁ idx₂).mpr hd)
        else 0 := by
    apply Subtype.ext; rw [coe_lmul_chenFractionSpace]
    conv_lhs => rw [← chenBasis_repr_sum f, ← chenBasis_repr_sum g]
    simp only [Submodule.coe_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun idx₁ h1 ↦ Finset.sum_congr rfl fun idx₂ h2 ↦ ?_
    have hd := (chenFractionSpace_isLocal_iff f g).mp hfg idx₁ h1 idx₂ h2
    simp only [hd, ↓reduceDIte, Submodule.coe_smul_of_tower, coe_lmul_chenFractionSpace]
    change ((chenBasis.repr f) idx₁ • (chenFrac idx₁ : ChenRatFunc)) *
        ((chenBasis.repr g) idx₂ • (chenFrac idx₂ : ChenRatFunc)) = _
    rw [smul_mul_smul_comm]
  rw [hmul]
  conv_rhs => rw [← chenBasis_repr_sum f, ← chenBasis_repr_sum g]
  simp only [map_sum, map_smul, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun idx₁ h1 ↦ Finset.sum_congr rfl fun idx₂ h2 ↦ ?_
  have hd := (chenFractionSpace_isLocal_iff f g).mp hfg idx₁ h1 idx₂ h2
  simp only [hd, ↓reduceDIte, map_smul, hbasis, smul_mul_smul_comm]

/-- Proposition 3.7 (`lem:Deltahomomorphism`, `eq:delhom`) in `ChenRatFunc ⊗[ℚ] ChenRatFunc`:
for any local pair `f ⊤ g`, $\Delta^{\mathrm{Ch}}(f \cdot g) =
\Delta^{\mathrm{Ch}}(f) \cdot \Delta^{\mathrm{Ch}}(g)$. -/
theorem coeChenTensor_chenCoprod_lmul {f g : ChenFractionSpace} (hfg : IsLocal f g) :
    coeChenTensor (chenCoprod (lmul f g hfg)) =
      coeChenTensor (chenCoprod f) * coeChenTensor (chenCoprod g) :=
  linearMap_lmul_eq_mul (coeChenTensor.comp chenCoprod)
    (fun _ _ h ↦ coeChenTensor_chenCoprod_lmul_basis h) hfg

/-- Componentwise tensor-product multiplicativity (`eq:delhom`) for `chenCoprod`. -/
theorem chenCoprod_listTensorLmul {f g : ChenFractionSpace} (hfg : IsLocal f g)
    (s t : List (ChenFractionSpace × ChenFractionSpace))
    (hs : chenCoprod f = (s.map fun p ↦ p.1 ⊗ₜ[ℚ] p.2).sum)
    (ht : chenCoprod g = (t.map fun q ↦ q.1 ⊗ₜ[ℚ] q.2).sum)
    (hloc : ∀ p ∈ s, ∀ q ∈ t, IsLocal p.1 q.1 ∧ IsLocal p.2 q.2) :
    chenCoprod (lmul f g hfg) = listTensorLmul s t hloc := by
  apply coeChenTensor_injective
  rw [coeChenTensor_chenCoprod_lmul hfg, hs, ht, coeChenTensor_listTensorLmul s t hloc]

/-- Proposition 3.7 (`lem:Deltahomomorphism`, `eq:delhom`): for every local pair `f ⊤ g`,
`chenCoprod (lmul f g hfg)` equals the componentwise local product of expansions of
`chenCoprod f` and `chenCoprod g`. -/
theorem chenCoprod_lmul {f g : ChenFractionSpace} (hfg : IsLocal f g) :
    ∃ s t : List (ChenFractionSpace × ChenFractionSpace),
      ∃ hloc : ∀ p ∈ s, ∀ q ∈ t, IsLocal p.1 q.1 ∧ IsLocal p.2 q.2,
      chenCoprod f = (s.map fun p ↦ p.1 ⊗ₜ[ℚ] p.2).sum ∧
      chenCoprod g = (t.map fun q ↦ q.1 ⊗ₜ[ℚ] q.2).sum ∧
      chenCoprod (lmul f g hfg) = listTensorLmul s t hloc := by
  obtain ⟨s, t, hs, ht, hloc⟩ :=
    let _ : LocalityCoalgebra ℚ ChenFractionSpace := chenLocalityCoalgebra
    LocalityCoalgebra.exists_polar_repr hfg
  exact ⟨s, t, hloc, hs, ht, chenCoprod_listTensorLmul hfg s t hs ht hloc⟩

/-! ### Part 5: Locality Bialgebra, Connected Grading, and Multi-Diff Hopf Algebra (Thm 3.8) -/

/-- Multiplicativity of `chenCounit` on local pairs (`L1107–1112`). -/
theorem chenCounit_lmul {f g : ChenFractionSpace} (hfg : IsLocal f g) :
    chenCounit (lmul f g hfg) = chenCounit f * chenCounit g := by
  refine linearMap_lmul_eq_mul chenCounit (fun idx₁ idx₂ h ↦ ?_) hfg
  by_cases h1 : idx₁ = ChenIdx.empty
  · rw [show lmul (chenFrac idx₁) (chenFrac idx₂) h = chenFrac idx₂ from Subtype.ext (by
      rw [coe_lmul_chenFractionSpace, h1, ← one_eq_chenFrac_empty, coe_one_chenFractionSpace,
        one_mul]), h1, ← one_eq_chenFrac_empty, chenCounit_one, one_mul]
  · by_cases h2 : idx₂ = ChenIdx.empty
    · rw [show lmul (chenFrac idx₁) (chenFrac idx₂) h = chenFrac idx₁ from Subtype.ext (by
        rw [coe_lmul_chenFractionSpace, h2, ← one_eq_chenFrac_empty, coe_one_chenFractionSpace,
          mul_one]), h2, ← one_eq_chenFrac_empty, chenCounit_one, mul_one]
    · rw [chenCounit_chenFrac_of_ne_empty h1, zero_mul, chenCounit_apply]
      by_contra hne
      have hdisj := (chenFrac_isLocal_iff idx₁ idx₂).mp h
      have hprod : lmul (chenFrac idx₁) (chenFrac idx₂) h =
          ⟨chenEval idx₁ * chenEval idx₂, chenEval_mul_mem_chenFractionSpace hdisj⟩ :=
        Subtype.ext (by rw [coe_lmul_chenFractionSpace, coe_chenFrac, coe_chenFrac])
      have hw := (chenEval_mul_support_varFinset_weight hdisj (hprod ▸ hne)).2
      rw [ChenIdx.weight_empty] at hw
      have hw1 : 0 < idx₁.weight :=
        Nat.pos_iff_ne_zero.mpr fun h0 ↦ h1 (ChenIdx.weight_eq_zero_iff.mp h0)
      omega

/-- Locality bialgebra structure $(\mathbb{Q} F^{\mathrm{Ch}}, \top, \cdot, \Delta^{\mathrm{Ch}},
1, \varepsilon)$ (`L1113`). -/
noncomputable instance instLocalityBialgebraChenFractionSpace :
    LocalityBialgebra ℚ ChenFractionSpace where
  toLocalityAlgebra := instLocalityCommAlgebraChenFractionSpace.toLocalityAlgebra
  comul := chenCoprod
  counit := chenCounit
  comul_mem_polarLocalTensor := chenCoprod_mem_polarLocalTensor
  coassoc := chenCoprod_coassoc
  rTensor_counit_comp_comul := rTensor_chenCounit_comp_chenCoprod
  lTensor_counit_comp_comul := lTensor_chenCounit_comp_chenCoprod
  counit_one := chenCounit_one
  counit_lmul := fun hfg ↦ chenCounit_lmul hfg
  comul_one := chenCoprod_one
  comul_lmul := fun hfg s t hs ht hloc ↦ chenCoprod_listTensorLmul hfg s t hs ht hloc

/-- `ℕ`-graded locality bialgebra structure on `ChenFractionSpace` by `chenWeightSubmodule`
(`L1157`). -/
noncomputable instance instLocalityGradedBialgebraChenFractionSpace :
    LocalityGradedBialgebra ℚ ChenFractionSpace chenWeightSubmodule where
  decompose' := directSum_isInternal_chenWeightSubmodule
  one_mem_zero := one_mem_chenWeightSubmodule_zero
  lmul_mem := instLocalityGradedAlgebraChenFractionSpace.lmul_mem
  comul_mem_graded_polarLocalTensor := chenCoprod_mem_graded_polarLocalTensor

/-- Connectedness of `ChenFractionSpace` as a graded locality coalgebra (`L1161`). -/
noncomputable instance instIsConnectedLocalityGradedCoalgebraChenFractionSpace :
    IsConnectedLocalityGradedCoalgebra ℚ ChenFractionSpace chenWeightSubmodule where
  ker_counit_eq_pos := ker_chenCounit_eq_pos

/-- Connectedness of `ChenFractionSpace` as a graded locality bialgebra (`L1163`). -/
noncomputable instance instIsConnectedLocalityGradedBialgebraChenFractionSpace :
    IsConnectedLocalityGradedBialgebra ℚ ChenFractionSpace chenWeightSubmodule :=
  IsConnectedLocalityGradedCoalgebra.isConnectedLocalityGradedBialgebra

/-- Takeuchi locality Hopf algebra structure on `ChenFractionSpace` (`t:fchDeltalocalhopf`). -/
noncomputable instance instLocalityHopfAlgebraChenFractionSpace :
    LocalityHopfAlgebra ℚ ChenFractionSpace where
  toLocalityBialgebra := instLocalityBialgebraChenFractionSpace
  antipode := takeuchiLocalityAntipode ℚ ChenFractionSpace chenWeightSubmodule
  antipode_preservesPolar := takeuchiLocalityAntipode_preservesPolar chenWeightSubmodule
  antipode_conv_id := takeuchiLocalityAntipode_conv_id chenWeightSubmodule
  id_conv_antipode := id_conv_takeuchiLocalityAntipode chenWeightSubmodule

/-- Compatibility of `instLocalityHopfAlgebraChenFractionSpace.antipode` with
`localityHopfAlgebraOfConnectedGraded`. -/
theorem chenFractionSpace_antipode_eq_connectedGraded :
    LocalityHopfAlgebra.antipode (R := ℚ) (B := ChenFractionSpace) =
      (localityHopfAlgebraOfConnectedGraded ℚ ChenFractionSpace
        chenWeightSubmodule).antipode :=
  (localityHopfAlgebraOfConnectedGraded_antipode chenWeightSubmodule).symm

/-- Locality multi-differential Hopf algebra structure on `ChenFractionSpace`
(`t:fchDeltalocalhopf`). -/
noncomputable instance instLocalityMultiDiffHopfAlgebraChenFractionSpace :
    LocalityMultiDiffHopfAlgebra ℚ ChenFractionSpace ℕ where
  toLocalityMultiDiffAlgebra := instLocalityMultiDiffAlgebraChenFractionSpace
  deriv_isLocalityCoderivation i :=
    ⟨chenPartial_preservesPolar i, by
      change chenCoprod ∘ₗ chenPartial i =
        ((chenPartial i).lTensor ChenFractionSpace +
          (chenPartial i).rTensor ChenFractionSpace) ∘ₗ chenCoprod
      rw [← chenTensorMapSum_def]; exact chenCoprod_comp_chenPartial i⟩

/-- Theorem 3.8 (`t:fchDeltalocalhopf`): $(\mathbb{Q} F^{\mathrm{Ch}}, \top, \cdot,
\Delta^{\mathrm{Ch}}, 1, \varepsilon, \{\partial_i\}_i)$ is a connected `ℕ`-graded locality
bialgebra and a locality multi-differential Hopf algebra whose antipode is Takeuchi's alternating
convolution antipode. -/
theorem chenFractionSpace_localityMultiDiffHopfAlgebra :
    IsConnectedLocalityGradedBialgebra ℚ ChenFractionSpace chenWeightSubmodule ∧
      Nonempty (LocalityMultiDiffHopfAlgebra ℚ ChenFractionSpace ℕ) ∧
      LocalityHopfAlgebra.antipode (R := ℚ) (B := ChenFractionSpace) =
        takeuchiLocalityAntipode ℚ ChenFractionSpace chenWeightSubmodule :=
  ⟨inferInstance, ⟨inferInstance⟩, rfl⟩

end Papers.arxiv_2401_01372
