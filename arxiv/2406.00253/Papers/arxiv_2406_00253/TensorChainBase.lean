module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Guo, "Symmetry of Derived Delooping
   Level", arXiv:2406.00253 (v2), https://arxiv.org/abs/2406.00253v2, DOI:
   https://doi.org/10.1007/s10468-025-10355-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00253.TensorProductFindim

/-!
# Flat-Sequence Extraction and `KRightMod` Tensor Instances

Supporting infrastructure for the total tensor product of exact resolution chains
(`Papers.arxiv_2406_00253.TensorChain`) in Ruoyu Guo's *Symmetry of Derived Delooping Level*
(`arXiv:2406.00253v2`, `Submission_v3.tex:498-518`). It equips tensor products of `KRightMod`
wrappers with `(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ`-module and finite-generation instances, extracts `FlatExactSeq`
data from `ExactResolutionChain`, and reconstructs an `ExactResolutionChain` from an exact
sequence of modules vanishing beyond degree `k`.

## Main declarations

* `instModuleTensorRightKRightMod`, `instModuleFiniteTensorRightKRightMod`:
  `(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ`-module and finite-generation instances on
  `KRightMod K Λ₁ X ⊗[K] KRightMod K Λ₂ Y`.
* `FlatExactSeq`, `flatExactSeqOfExactResolutionChain`: `ℕ`-indexed exact resolution representation
  and extraction from `ExactResolutionChain` preserving `termPack`.
* `exactResolutionChainOfFlat`, `exactResolutionChainOfFlat_termPack`: reconstruction of an
  `ExactResolutionChain` from a `FlatExactSeq`-style sequence and its term-pack identification.

## Source correspondence

* `Submission_v3.tex:498-518` (`arXiv:2406.00253v2`, Section 4):
  * Lemma `\label{lem:tensor product}` (1): infrastructure converting between finite-length exact
    sequences `0 → C_m → ⋯ → C_0 → M → 0` and `ℕ`-indexed complexes for the total tensor complex.
-/

namespace Papers.arxiv_2406_00253

open MulOpposite TensorProduct

universe u

@[expose] public section

/-- Canonical `(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ`-module instance on
`KRightMod K Λ₁ X ⊗[K] KRightMod K Λ₂ Y`. -/
instance instModuleTensorRightKRightMod (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (X Y : Type u) [AddCommGroup X] [Module Λ₁ᵐᵒᵖ X] [AddCommGroup Y] [Module Λ₂ᵐᵒᵖ Y] :
    Module (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ X ⊗[K] KRightMod K Λ₂ Y) :=
  moduleTensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ X) (KRightMod K Λ₂ Y)

/-- Finite generation of `KRightMod K Λ₁ X ⊗[K] KRightMod K Λ₂ Y` over `(Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ`
when `X` and `Y` are finitely generated over `Λ₁ᵐᵒᵖ` and `Λ₂ᵐᵒᵖ`. -/
instance instModuleFiniteTensorRightKRightMod (K : Type u) [Field K]
    (Λ₁ : Type u) [Ring Λ₁] [Algebra K Λ₁]
    (Λ₂ : Type u) [Ring Λ₂] [Algebra K Λ₂]
    (X Y : Type u) [AddCommGroup X] [Module Λ₁ᵐᵒᵖ X] [Module.Finite Λ₁ᵐᵒᵖ X]
    [AddCommGroup Y] [Module Λ₂ᵐᵒᵖ Y] [Module.Finite Λ₂ᵐᵒᵖ Y] :
    Module.Finite (Λ₁ ⊗[K] Λ₂)ᵐᵒᵖ (KRightMod K Λ₁ X ⊗[K] KRightMod K Λ₂ Y) :=
  moduleFinite_tensorRight K Λ₁ Λ₂ (KRightMod K Λ₁ X) (KRightMod K Λ₂ Y)

/-- Flattened `ℕ`-indexed representation of an exact resolution `⋯ → C₁ → C₀ → M → 0`
vanishing in degrees strictly above `n`. -/
structure FlatExactSeq (A : Type u) [Ring A]
    (M : Type u) [AddCommGroup M] [Module Aᵐᵒᵖ M] (n : ℕ) where
  /-- Degree-`i` term carrier. -/
  term : ℕ → Type u
  /-- Additive group instance on `term i`. -/
  hGrp : ∀ i, AddCommGroup (term i)
  /-- Right `A`-module instance on `term i`. -/
  hMod : ∀ i, Module Aᵐᵒᵖ (term i)
  /-- Finite-generation instance on `term i` over `Aᵐᵒᵖ`. -/
  hFin : ∀ i, Module.Finite Aᵐᵒᵖ (term i)
  /-- Vanishing of `term i` as a `Subsingleton` for all degrees `n < i`. -/
  sub_gt : ∀ i, n < i → Subsingleton (term i)
  /-- Augmentation surjection `term 0 → M`. -/
  aug : @LinearMap Aᵐᵒᵖ Aᵐᵒᵖ _ _ (RingHom.id Aᵐᵒᵖ) (term 0) M
    (hGrp 0).toAddCommMonoid _ (hMod 0) _
  /-- Differential `term (i + 1) → term i`. -/
  d : ∀ i, @LinearMap Aᵐᵒᵖ Aᵐᵒᵖ _ _ (RingHom.id Aᵐᵒᵖ) (term (i + 1)) (term i)
    (hGrp (i + 1)).toAddCommMonoid (hGrp i).toAddCommMonoid (hMod (i + 1)) (hMod i)
  /-- Surjectivity of the augmentation map `aug`. -/
  aug_surj : Function.Surjective aug
  /-- Complex condition `aug ∘ d 0 = 0`. -/
  comp0 : aug.comp (d 0) = 0
  /-- Exactness at degree `0`: `ker aug ⊆ im (d 0)`. -/
  exact0 : ∀ x, aug x = 0 → ∃ y, d 0 y = x
  /-- Complex condition `d i ∘ d (i + 1) = 0` for all `i`. -/
  d_comp : ∀ i, (d i).comp (d (i + 1)) = 0
  /-- Exactness at degree `i + 1`: `ker (d i) ⊆ im (d (i + 1))`. -/
  exact_d : ∀ i x, d i x = 0 → ∃ y, d (i + 1) y = x

end

private noncomputable def chainDataOfExactResolutionChain {A : Type u} [Ring A]
    {n : ℕ} {M : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (ch : ExactResolutionChain A M n) :
    Σ' (term : ℕ → Type u) (hGrp : ∀ i, AddCommGroup (term i))
      (hMod : ∀ i, Module Aᵐᵒᵖ (term i)) (hFin : ∀ i, Module.Finite Aᵐᵒᵖ (term i)),
      (∀ i, n < i → Subsingleton (term i)) ∧
      (∃ (aug : @LinearMap Aᵐᵒᵖ Aᵐᵒᵖ _ _ (RingHom.id Aᵐᵒᵖ) (term 0) M
           (hGrp 0).toAddCommMonoid _ (hMod 0) _)
         (d : ∀ i, @LinearMap Aᵐᵒᵖ Aᵐᵒᵖ _ _ (RingHom.id Aᵐᵒᵖ) (term (i + 1)) (term i)
           (hGrp (i + 1)).toAddCommMonoid (hGrp i).toAddCommMonoid (hMod (i + 1)) (hMod i)),
        Function.Surjective aug ∧
        aug.comp (d 0) = 0 ∧
        (∀ x, aug x = 0 → ∃ y, d 0 y = x) ∧
        (∀ i, (d i).comp (d (i + 1)) = 0) ∧
        (∀ i x, d i x = 0 → ∃ y, d (i + 1) y = x) ∧
        (∀ (i : ℕ) (hi : i ≤ n),
          ch.termPack i hi = ⟨term i, hGrp i, hMod i, hFin i⟩)) := by
  induction ch with
  | zero C₀ e₀ =>
    let term0 : ℕ → Type u := fun i ↦ match i with | 0 => C₀ | _ + 1 => PUnit.{u + 1}
    let hGrp0 : ∀ i, AddCommGroup (term0 i) :=
      fun i ↦ match i with | 0 => inferInstance | _ + 1 => inferInstance
    let hMod0 : ∀ i, Module Aᵐᵒᵖ (term0 i) :=
      fun i ↦ match i with | 0 => inferInstance | _ + 1 => inferInstance
    let hFin0 : ∀ i, Module.Finite Aᵐᵒᵖ (term0 i) :=
      fun i ↦ match i with | 0 => inferInstance | _ + 1 => inferInstance
    refine ⟨term0, hGrp0, hMod0, hFin0, fun i hi ↦ ?_,
      ⟨e₀.toLinearMap, fun _ ↦ 0, e₀.surjective, ?_, ?_, ?_, ?_, ?_⟩⟩
    · cases i with
      | zero => exact absurd hi (Nat.not_lt_zero _)
      | succ _ => exact inferInstance
    · ext ⟨⟩
      exact map_zero e₀
    · intro x hx
      refine ⟨PUnit.unit, ?_⟩
      exact (e₀.injective (hx.trans (map_zero e₀).symm)).symm
    · intro i
      refine LinearMap.ext fun z ↦ ?_
      cases z
      rfl
    · intro i _ _
      exact ⟨PUnit.unit, Subsingleton.elim _ _⟩
    · intro i hi
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0
      rfl
  | succ C₀ π hπ tail ih =>
    obtain ⟨tTerm, tGrp, tMod, tFin, hSub, hexists⟩ := ih
    let term : ℕ → Type u := fun i ↦ match i with | 0 => C₀ | j + 1 => tTerm j
    let hGrp : ∀ i, AddCommGroup (term i) :=
      fun i ↦ match i with | 0 => inferInstance | j + 1 => tGrp j
    let hMod : ∀ i, Module Aᵐᵒᵖ (term i) :=
      fun i ↦ match i with | 0 => inferInstance | j + 1 => tMod j
    let hFin : ∀ i, Module.Finite Aᵐᵒᵖ (term i) :=
      fun i ↦ match i with | 0 => inferInstance | j + 1 => tFin j
    refine ⟨term, hGrp, hMod, hFin, fun i hi ↦ ?_, ?_⟩
    · cases i with
      | zero => exact absurd hi (Nat.not_lt_zero _)
      | succ j => exact hSub j (Nat.lt_of_succ_lt_succ hi)
    · obtain ⟨augT, dT, haugT, hcomp0T, hex0T, hcompT, hexT, hpackT⟩ := hexists
      let d0 : @LinearMap Aᵐᵒᵖ Aᵐᵒᵖ _ _ (RingHom.id Aᵐᵒᵖ) (term 1) (term 0)
        (hGrp 1).toAddCommMonoid (hGrp 0).toAddCommMonoid (hMod 1) (hMod 0) :=
        (LinearMap.ker π).subtype.comp augT
      refine ⟨π, fun i ↦ match i with | 0 => d0 | j + 1 => dT j, hπ, ?_, ?_, ?_, ?_, ?_⟩
      · ext y
        exact LinearMap.mem_ker.mp (augT y).2
      · intro x hx
        obtain ⟨y, hy⟩ := haugT ⟨x, LinearMap.mem_ker.mpr hx⟩
        exact ⟨y, congr_arg Subtype.val hy⟩
      · intro i
        cases i with
        | zero =>
          ext z
          change ((augT (dT 0 z) : LinearMap.ker π) : C₀) = 0
          have h0 : augT (dT 0 z) = 0 := LinearMap.congr_fun hcomp0T z
          rw [h0]
          rfl
        | succ j => exact hcompT j
      · intro i x hx
        cases i with
        | zero =>
          have hx' : augT x = 0 := Subtype.ext hx
          exact hex0T x hx'
        | succ j => exact hexT j x hx
      · intro i hi
        cases i with
        | zero => rfl
        | succ j => exact hpackT j (Nat.succ_le_succ_iff.mp hi)

/-- Extract a `FlatExactSeq A M n` from an `ExactResolutionChain A M n`. -/
public noncomputable def flatExactSeqOfExactResolutionChain {A : Type u} [Ring A]
    {n : ℕ} {M : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (ch : ExactResolutionChain A M n) :
    Σ' (s : FlatExactSeq A M n),
      ∀ (i : ℕ) (hi : i ≤ n), ch.termPack i hi = ⟨s.term i, s.hGrp i, s.hMod i, s.hFin i⟩ :=
  let cd := chainDataOfExactResolutionChain ch
  let hspec := cd.2.2.2.2.2.choose_spec.choose_spec
  ⟨{ term := cd.1
     hGrp := cd.2.1
     hMod := cd.2.2.1
     hFin := cd.2.2.2.1
     sub_gt := cd.2.2.2.2.1
     aug := cd.2.2.2.2.2.choose
     d := cd.2.2.2.2.2.choose_spec.choose
     aug_surj := hspec.1
     comp0 := hspec.2.1
     exact0 := hspec.2.2.1
     d_comp := hspec.2.2.2.1
     exact_d := hspec.2.2.2.2.1 }, hspec.2.2.2.2.2⟩

attribute [irreducible] flatExactSeqOfExactResolutionChain

/-- Reconstruct an `ExactResolutionChain S Z k` from an exact sequence of `Sᵐᵒᵖ`-modules
vanishing strictly above degree `r + k`. -/
public noncomputable def exactResolutionChainOfFlat {S : Type u} [Ring S]
    (term : ℕ → Type u) (hGrp : ∀ i, AddCommGroup (term i))
    (hMod : ∀ i, Module Sᵐᵒᵖ (term i)) (hFin : ∀ i, Module.Finite Sᵐᵒᵖ (term i))
    (d : ∀ i, @LinearMap Sᵐᵒᵖ Sᵐᵒᵖ _ _ (RingHom.id Sᵐᵒᵖ) (term (i + 1)) (term i)
      (hGrp (i + 1)).toAddCommMonoid (hGrp i).toAddCommMonoid (hMod (i + 1)) (hMod i))
    (d_comp_d : ∀ i, (d i).comp (d (i + 1)) = 0)
    (exact_d : ∀ i x, d i x = 0 → ∃ y, d (i + 1) y = x) :
    ∀ (k r : ℕ) (_ : Subsingleton (term (r + k + 1)))
      {Z : Type u} [AddCommGroup Z] [Module Sᵐᵒᵖ Z]
      (π : @LinearMap Sᵐᵒᵖ Sᵐᵒᵖ _ _ (RingHom.id Sᵐᵒᵖ) (term r) Z
        (hGrp r).toAddCommMonoid _ (hMod r) _)
      (_ : Function.Surjective π)
      (_ : π.comp (d r) = 0)
      (_ : ∀ x, π x = 0 → ∃ y, d r y = x),
      ExactResolutionChain S Z k
  | 0, r, _, Z, _, _, π, hπ, _, hex => by
    let _ := hGrp r; let _ := hMod r; let _ := hFin r
    let _ := hGrp (r + 1); let _ := hMod (r + 1)
    have hinj : Function.Injective π := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      obtain ⟨y, rfl⟩ := hex x (LinearMap.mem_ker.mp hx)
      rw [Subsingleton.elim y 0, map_zero, Submodule.mem_bot]
    exact .zero (term r) (LinearEquiv.ofBijective π ⟨hinj, hπ⟩)
  | k + 1, r, hsub, Z, _, _, π, hπ, hcomp, hex => by
    let _ := hGrp r; let _ := hMod r; let _ := hFin r
    let _ := hGrp (r + 1); let _ := hMod (r + 1); let _ := hFin (r + 1)
    let _ := hGrp (r + 2); let _ := hMod (r + 2)
    have hsub' : Subsingleton (term ((r + 1) + k + 1)) := by
      have heq : (r + 1) + k + 1 = r + (k + 1) + 1 := by omega
      exact heq ▸ hsub
    let π' : term (r + 1) →ₗ[Sᵐᵒᵖ] LinearMap.ker π :=
      (d r).codRestrict (LinearMap.ker π) fun y ↦
        LinearMap.mem_ker.mpr (LinearMap.congr_fun hcomp y)
    have hπ' : Function.Surjective π' := by
      rintro ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := hex x (LinearMap.mem_ker.mp hx)
      exact ⟨y, rfl⟩
    have hcomp' : π'.comp (d (r + 1)) = 0 := by
      ext z
      change d r (d (r + 1) z) = 0
      exact LinearMap.congr_fun (d_comp_d r) z
    have hex' : ∀ x, π' x = 0 → ∃ y, d (r + 1) y = x := fun x hx ↦
      exact_d r x (congr_arg Subtype.val hx)
    exact .succ (term r) π hπ
      (exactResolutionChainOfFlat term hGrp hMod hFin d d_comp_d exact_d k (r + 1) hsub'
        π' hπ' hcomp' hex')

/-- Degree-`i` term-pack identification for `exactResolutionChainOfFlat`: the `i`-th
`FiniteRightModule` of the reconstructed chain equals `⟨term (r + i), hGrp, hMod, hFin⟩`. -/
public lemma exactResolutionChainOfFlat_termPack {S : Type u} [Ring S]
    (term : ℕ → Type u) (hGrp : ∀ i, AddCommGroup (term i))
    (hMod : ∀ i, Module Sᵐᵒᵖ (term i)) (hFin : ∀ i, Module.Finite Sᵐᵒᵖ (term i))
    (d : ∀ i, @LinearMap Sᵐᵒᵖ Sᵐᵒᵖ _ _ (RingHom.id Sᵐᵒᵖ) (term (i + 1)) (term i)
      (hGrp (i + 1)).toAddCommMonoid (hGrp i).toAddCommMonoid (hMod (i + 1)) (hMod i))
    (d_comp_d : ∀ i, (d i).comp (d (i + 1)) = 0)
    (exact_d : ∀ i x, d i x = 0 → ∃ y, d (i + 1) y = x)
    (k r : ℕ) (hsub : Subsingleton (term (r + k + 1)))
    {Z : Type u} [AddCommGroup Z] [Module Sᵐᵒᵖ Z]
    (π : @LinearMap Sᵐᵒᵖ Sᵐᵒᵖ _ _ (RingHom.id Sᵐᵒᵖ) (term r) Z
      (hGrp r).toAddCommMonoid _ (hMod r) _)
    (hπ : Function.Surjective π)
    (hcomp : π.comp (d r) = 0)
    (hex : ∀ x, π x = 0 → ∃ y, d r y = x)
    (i : ℕ) (hi : i ≤ k) :
    (exactResolutionChainOfFlat term hGrp hMod hFin d d_comp_d exact_d k r hsub
      π hπ hcomp hex).termPack i hi =
      ⟨term (r + i), hGrp (r + i), hMod (r + i), hFin (r + i)⟩ := by
  induction k generalizing r Z i with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    rfl
  | succ k ih =>
    cases i with
    | zero =>
      rw [exactResolutionChainOfFlat]
      rfl
    | succ j =>
      let _ := hGrp r; let _ := hMod r; let _ := hFin r
      let _ := hGrp (r + 1); let _ := hMod (r + 1); let _ := hFin (r + 1)
      let _ := hGrp (r + 2); let _ := hMod (r + 2)
      have hsub' : Subsingleton (term ((r + 1) + k + 1)) := by
        have heq : (r + 1) + k + 1 = r + (k + 1) + 1 := by omega
        exact heq ▸ hsub
      let π' : term (r + 1) →ₗ[Sᵐᵒᵖ] LinearMap.ker π :=
        (d r).codRestrict (LinearMap.ker π) fun y ↦
          LinearMap.mem_ker.mpr (LinearMap.congr_fun hcomp y)
      have hπ' : Function.Surjective π' := by
        rintro ⟨x, hx⟩
        obtain ⟨y, rfl⟩ := hex x (LinearMap.mem_ker.mp hx)
        exact ⟨y, rfl⟩
      have hcomp' : π'.comp (d (r + 1)) = 0 := by
        ext z
        change d r (d (r + 1) z) = 0
        exact LinearMap.congr_fun (d_comp_d r) z
      have hex' : ∀ x, π' x = 0 → ∃ y, d (r + 1) y = x := fun x hx ↦
        exact_d r x (congr_arg Subtype.val hx)
      have hrec := ih (r + 1) hsub' π' hπ' hcomp' hex' j (Nat.succ_le_succ_iff.mp hi)
      have heq : r + 1 + j = r + (j + 1) := by omega
      have hstep : (exactResolutionChainOfFlat term hGrp hMod hFin d d_comp_d exact_d (k + 1) r hsub
          π hπ hcomp hex).termPack (j + 1) hi =
          (exactResolutionChainOfFlat term hGrp hMod hFin d d_comp_d exact_d k (r + 1) hsub'
            π' hπ' hcomp' hex').termPack j (Nat.succ_le_succ_iff.mp hi) := by
        rw [exactResolutionChainOfFlat]
        rfl
      have hterm_eq : (⟨term (r + 1 + j), hGrp (r + 1 + j), hMod (r + 1 + j),
          hFin (r + 1 + j)⟩ : FiniteRightModule S) =
          ⟨term (r + (j + 1)), hGrp (r + (j + 1)), hMod (r + (j + 1)), hFin (r + (j + 1))⟩ := by
        rw [heq]
      exact hstep.trans (hrec.trans hterm_eq)

end Papers.arxiv_2406_00253
