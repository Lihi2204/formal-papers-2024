module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frederik Uy, Dorian A. Gangloff,
   "Qudit-based quantum error-correcting codes from irreducible representations of SU(d)",
   arXiv:2410.02407 (v1), https://arxiv.org/abs/2410.02407. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
public import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg

/-!
# Shared Definitions for Qudit QECCs from Irreducible Representations of `SU(d)`

Core mathematical objects and predicates for formalizing Uy and Gangloff (`arXiv:2410.02407v1`)
under standard Lean axioms:
- The logical qudit Hilbert space `QuditSpace d = EuclideanSpace ℂ (ZMod d)` and the
  `N`-qudit physical Hilbert space `MultiQuditSpace d N = EuclideanSpace ℂ (Fin N → ZMod d)`.
- The totally symmetric subspace `symSpace d N` (`Sym^N(ℂ^d)`), weight vectors `WeightVec d N`,
  permutation-invariant basis vectors `symBasisVec u` (`|S_u⟩`), their multinomial norm and
  orthogonality, and the dimension identity `finrank ℂ (symSpace d N) = Nat.choose (N + d - 1) N`.
- The symmetric tensor power representation `symSUdRep` of `SU(d)` (`π_{d;N}`), the faithful
  `d`-dimensional representations `hwRep` (`ρ_z`) of `TauCeti.HeisenbergGroup (ZMod d)` (`HW(d)`),
  the logical operators `opX`/`opZ`, and the Lie-algebra derivation operators `lieDerivation`,
  `opS`, `opA`, `opD`, and error basis `errorBasis`.
- Covariant qudit codes (`IsQuditCode`), Knill–Laflamme error-correcting codes (`IsQECC`),
  reduced conditions (`CondC1`–`CondC5`), sparsity (`IsSparse`), doubly permutation-invariant
  codes (`Vset`, `Wset`, `permRel`, `dpiVec`, `dsymSpace`, `IsDPI`, `IsSDPI`), and the three
  quadratic forms (`QF1`, `QF2`, `QF3`).

## Main declarations

- `QuditSpace`, `MultiQuditSpace`, `logicalKet`, `symSpace`, `WeightVec`, `symBasisVec`,
  `symBasis`, `finrank_symSpace`.
- `symRepOp`, `symSUdRep`, `hwMatrix`, `hwRep`, `symHWRep`, `opX`, `opZ`.
- `lieDerivation`, `matS`, `matA`, `matD`, `opS`, `opA`, `opD`, `errorBasis`.
- `IsQuditCode`, `IsQECC`, `CondC1`, `CondC2Pair`, `CondC2`, `CondC3`, `CondC4`, `CondC5`,
  `IsSparse`, `Vset`, `Wset`, `permWeight`, `permRel`, `orbitR`, `dpiVec`, `dsymSpace`, `IsDPI`,
  `IsSDPI`, `QF1`, `QF2`, `QF3`.

## Source correspondence

- `ms.tex:125–155`: code definition, `Sym^N(ℂ^d)`, `|S_u⟩`, and `π_{d;N}`.
- `ms.tex:157–215`: Heisenberg–Weyl group `HW(d)`, faithful irreps `ρ_z`, and `IsQuditCode`.
- `ms.tex:289–340`: Knill–Laflamme conditions, `su(d)` error basis, and `(C1)`–`(C4)` (repaired
  with `(C5)`).
- `ms.tex:346–447`: sparse codes, doubly permutation-invariant codes, and `(QF1)`–`(QF3)`.

## Formalization Notes

- Repaired `hwMatrix` swaps the exponents `a` and `b` from `ms.tex:180` so `hwRep` is a group
  homomorphism; `CondC5` is added to handle general non-sparse codes in Theorem 5 (`ms.tex:331`).
  Disproofs and detailed notes live in `BranchingRules.lean`, `Theorem5Counterexample.lean`, and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_02407

open scoped ComplexConjugate InnerProductSpace Matrix

/-- Logical `d`-level qudit Hilbert space `ℂ^d`, indexed by `ZMod d`. -/
abbrev QuditSpace (d : ℕ) := EuclideanSpace ℂ (ZMod d)

/-- Physical `N`-qudit tensor-product Hilbert space `(ℂ^d)^{⊗ N}`. -/
abbrev MultiQuditSpace (d N : ℕ) := EuclideanSpace ℂ (Fin N → ZMod d)

/-- Computational basis ket `|k⟩_L` in the logical qudit Hilbert space. -/
noncomputable def logicalKet {d : ℕ} (k : ZMod d) : QuditSpace d :=
  EuclideanSpace.single k (1 : ℂ)

@[simp]
theorem logicalKet_apply {d : ℕ} (k j : ZMod d) :
    logicalKet k j = if j = k then 1 else 0 := by
  simp [logicalKet, EuclideanSpace.single]

@[simp]
theorem inner_logicalKet {d : ℕ} [NeZero d] (j k : ZMod d) :
    ⟪logicalKet j, logicalKet k⟫_ℂ = if j = k then 1 else 0 := by
  simp [logicalKet, EuclideanSpace.inner_single_left, EuclideanSpace.single]

theorem logicalKet_orthonormal (d : ℕ) [NeZero d] :
    Orthonormal ℂ (logicalKet (d := d)) := by
  rw [orthonormal_iff_ite]
  intro i j
  exact inner_logicalKet i j

/-! ### Symmetric subspace `Sym^N(ℂ^d)` and permutation-invariant basis -/

/-- The totally symmetric subspace `Sym^N(ℂ^d) ⊆ (ℂ^d)^{⊗ N}` of permutation-invariant states. -/
def symSpace (d N : ℕ) : Submodule ℂ (MultiQuditSpace d N) where
  carrier := {ψ | ∀ (σ : Equiv.Perm (Fin N)) (f : Fin N → ZMod d), ψ (f ∘ σ) = ψ f}
  add_mem' {ψ φ} hψ hφ σ f := by
    change ψ (f ∘ σ) + φ (f ∘ σ) = ψ f + φ f
    rw [hψ σ f, hφ σ f]
  zero_mem' σ f := rfl
  smul_mem' c {ψ} hψ σ f := by
    change c * ψ (f ∘ σ) = c * ψ f
    rw [hψ σ f]

@[simp]
theorem mem_symSpace_iff {d N : ℕ} {ψ : MultiQuditSpace d N} :
    ψ ∈ symSpace d N ↔ ∀ (σ : Equiv.Perm (Fin N)) (f : Fin N → ZMod d), ψ (f ∘ σ) = ψ f := by
  rfl

/-- Weight (occupation-count) vectors `u ∈ ℕ_0^d` with `∑_ξ u_ξ = N`. -/
abbrev WeightVec (d N : ℕ) [NeZero d] := {u : ZMod d → ℕ // ∑ ξ : ZMod d, u ξ = N}

/-- Weight vector counting occurrences of each qudit basis level in a tuple `f : Fin N → ZMod d`. -/
def countOf {d N : ℕ} [NeZero d] (f : Fin N → ZMod d) : WeightVec d N :=
  ⟨fun ξ => (Finset.univ.filter fun m : Fin N => f m = ξ).card, by
    simpa using (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm⟩

@[simp]
theorem countOf_apply {d N : ℕ} [NeZero d] (f : Fin N → ZMod d) (ξ : ZMod d) :
    (countOf f).1 ξ = (Finset.univ.filter fun m : Fin N => f m = ξ).card := by
  rfl

theorem countOf_comp_perm {d N : ℕ} [NeZero d] (f : Fin N → ZMod d)
    (σ : Equiv.Perm (Fin N)) : countOf (f ∘ σ) = countOf f := by
  ext ξ
  simp only [countOf_apply, Function.comp_apply]
  refine Finset.card_bij (fun m _ => σ m) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    exact hm
  · intro m₁ _ m₂ _ h
    exact σ.injective h
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    refine ⟨σ.symm m, ?_, by simp⟩
    simp [hm]

/-- Equivalence between weight vectors `WeightVec d N` and `Sym (ZMod d) N`. -/
noncomputable def weightVecEquivSym (d N : ℕ) [NeZero d] :
    WeightVec d N ≃ Sym (ZMod d) N where
  toFun u := ⟨∑ ξ : ZMod d, Multiset.replicate (u.1 ξ) ξ, by
    rw [Multiset.card_sum]
    simpa using u.2⟩
  invFun s := ⟨fun ξ => Multiset.count ξ s.1, by
    calc
      ∑ ξ : ZMod d, Multiset.count ξ s.1
          = ∑ ξ ∈ s.1.toFinset, Multiset.count ξ s.1 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) ?_
            intro ξ _ hξ
            exact Multiset.count_eq_zero.mpr (by simpa using hξ)
      _ = Multiset.card s.1 := Multiset.toFinset_sum_count_eq s.1
      _ = N := s.2⟩
  left_inv u := by
    ext ξ
    simp only [Multiset.count_sum', Multiset.count_replicate]
    simp
  right_inv s := by
    apply Subtype.ext
    ext ξ
    simp only [Multiset.count_sum', Multiset.count_replicate]
    simp

/-- Finite-type instance on `WeightVec d N` inherited from `Sym (ZMod d) N`. -/
noncomputable scoped instance instFintypeWeightVec (d N : ℕ) [NeZero d] :
    Fintype (WeightVec d N) :=
  Fintype.ofEquiv (Sym (ZMod d) N) (weightVecEquivSym d N).symm

theorem card_weightVec (d N : ℕ) [NeZero d] :
    Fintype.card (WeightVec d N) = Nat.choose (N + d - 1) N := by
  rw [Fintype.card_congr (weightVecEquivSym d N), Sym.card_sym_eq_multichoose, ZMod.card,
    Nat.multichoose_eq]
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have h : d + N - 1 = N + d - 1 := by omega
  rw [h]

theorem countOf_eq_imp_exists_perm {d N : ℕ} [NeZero d] {f g : Fin N → ZMod d}
    (h : countOf f = countOf g) : ∃ σ : Equiv.Perm (Fin N), f ∘ σ = g := by
  have hcard : ∀ ξ : ZMod d,
      (Finset.univ.filter fun m : Fin N => f m = ξ).card =
        (Finset.univ.filter fun m : Fin N => g m = ξ).card := fun ξ => by
    have := congrArg (fun u : WeightVec d N => u.1 ξ) h
    simpa [countOf_apply] using this
  let eFiber : ∀ ξ : ZMod d, {m : Fin N // g m = ξ} ≃ {m : Fin N // f m = ξ} := fun ξ =>
    { toFun := fun x =>
        let y := (Finset.equivOfCardEq (hcard ξ)).symm
          ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        ⟨y.1, (Finset.mem_filter.mp y.2).2⟩
      invFun := fun y =>
        let x := Finset.equivOfCardEq (hcard ξ)
          ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
        ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      left_inv := fun x => by
        ext
        simp
      right_inv := fun y => by
        ext
        simp }
  let σEquiv : Fin N ≃ Fin N :=
    (Equiv.sigmaFiberEquiv g).symm.trans
      ((Equiv.sigmaCongrRight eFiber).trans (Equiv.sigmaFiberEquiv f))
  refine ⟨σEquiv, ?_⟩
  funext m
  exact (eFiber (g m) ⟨m, rfl⟩).2

theorem exists_fun_countOf_eq {d N : ℕ} [NeZero d] (u : WeightVec d N) :
    ∃ f : Fin N → ZMod d, countOf f = u := by
  have hcard : Fintype.card (Σ ξ : ZMod d, Fin (u.1 ξ)) = Fintype.card (Fin N) := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    exact u.2
  let e : Fin N ≃ Σ ξ : ZMod d, Fin (u.1 ξ) := (Fintype.equivOfCardEq hcard).symm
  refine ⟨fun m => (e m).1, ?_⟩
  ext ξ
  simp only [countOf_apply]
  trans Fintype.card (Fin (u.1 ξ))
  · rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun x => Eq.rec (motive := fun ξ' _ => Fin (u.1 ξ')) (e x.1).2 x.2
        invFun := fun k => ⟨e.symm ⟨ξ, k⟩, by simp⟩
        left_inv := fun x => by
          rcases x with ⟨m, hm⟩
          apply Subtype.ext
          dsimp only
          have h1 : (⟨ξ, Eq.rec (motive := fun ξ' _ => Fin (u.1 ξ')) (e m).2 hm⟩ :
              Σ ξ' : ZMod d, Fin (u.1 ξ')) = e m := by
            generalize he : e m = p at hm ⊢
            rcases p with ⟨ξ', k'⟩
            dsimp only at hm ⊢
            subst hm
            rfl
          rw [h1, Equiv.symm_apply_apply]
        right_inv := fun k => by
          have hval : ∀ {ξ' : ZMod d} (h : ξ' = ξ) (y : Fin (u.1 ξ')),
              (Eq.rec (motive := fun a _ => Fin (u.1 a)) y h).1 = y.1 := by
            rintro _ rfl y
            rfl
          apply Fin.ext
          dsimp only
          rw [hval, Equiv.apply_symm_apply] }
  · simp

/-- Cardinality of the `countOf` fiber equals the multinomial coefficient `N! / ∏ u_ξ!`. -/
theorem card_filter_countOf_eq {d N : ℕ} [NeZero d] (u : WeightVec d N) :
    (Finset.univ.filter fun f : Fin N → ZMod d => countOf f = u).card =
      Nat.multinomial Finset.univ u.1 := by
  obtain ⟨f₀, hf₀⟩ := exists_fun_countOf_eq u
  let Stab : Type := ∀ ξ : ZMod d, Equiv.Perm {m : Fin N // f₀ m = ξ}
  have hcardStab : Fintype.card Stab = ∏ ξ : ZMod d, Nat.factorial (u.1 ξ) := by
    simp only [Stab, Fintype.card_pi, Fintype.card_perm]
    refine Finset.prod_congr rfl fun ξ _ => ?_
    congr 1
    rw [Fintype.card_subtype]
    have := congrArg (fun w : WeightVec d N => w.1 ξ) hf₀
    simpa [countOf_apply] using this
  have hbij :
      Fintype.card (Equiv.Perm (Fin N)) =
        (Finset.univ.filter fun f : Fin N → ZMod d => countOf f = u).card *
          Fintype.card Stab := by
    rw [← Fintype.card_subtype, ← Fintype.card_prod]
    let fiberPerm : {f : Fin N → ZMod d // countOf f = u} → Equiv.Perm (Fin N) := fun f =>
      Classical.choose (countOf_eq_imp_exists_perm (hf₀.trans f.2.symm))
    have hfp : ∀ f : {f : Fin N → ZMod d // countOf f = u}, f₀ ∘ fiberPerm f = f.1 :=
      fun f => Classical.choose_spec (countOf_eq_imp_exists_perm (hf₀.trans f.2.symm))
    let liftStab : Stab → Equiv.Perm (Fin N) := fun τ =>
      (Equiv.sigmaFiberEquiv f₀).symm.trans
        ((Equiv.sigmaCongrRight fun ξ => τ ξ).trans (Equiv.sigmaFiberEquiv f₀))
    have hlift_apply : ∀ (τ : Stab) (m : Fin N), liftStab τ m = (τ (f₀ m) ⟨m, rfl⟩).1 :=
      fun _ _ => rfl
    have hlift_fix : ∀ τ : Stab, f₀ ∘ liftStab τ = f₀ := by
      intro τ
      funext m
      exact (τ (f₀ m) ⟨m, rfl⟩).2
    let eTotal : Equiv.Perm (Fin N) ≃
        {f : Fin N → ZMod d // countOf f = u} × Stab :=
      { toFun := fun σ =>
          let f : {f : Fin N → ZMod d // countOf f = u} :=
            ⟨f₀ ∘ σ, by rw [countOf_comp_perm, hf₀]⟩
          let ρ : Equiv.Perm (Fin N) := (fiberPerm f).symm.trans σ
          have hρ : ∀ m, f₀ (ρ m) = f₀ m := by
            intro m
            have h1 := congrFun (hfp f) ((fiberPerm f).symm m)
            simpa [ρ, f] using h1.symm
          let τ : Stab := fun ξ =>
            { toFun := fun x => ⟨ρ x.1, by rw [hρ, x.2]⟩
              invFun := fun y => ⟨ρ.symm y.1, by
                have := hρ (ρ.symm y.1)
                simp only [Equiv.apply_symm_apply] at this
                rw [← this, y.2]⟩
              left_inv := fun x => by ext; simp
              right_inv := fun y => by ext; simp }
          (f, τ)
        invFun := fun p => (fiberPerm p.1).trans (liftStab p.2)
        left_inv := fun σ => by
          apply Equiv.ext
          intro m
          dsimp only [Equiv.trans_apply]
          rw [hlift_apply]
          simp
        right_inv := fun ⟨f, τ⟩ => by
          have hf1 : f₀ ∘ ((fiberPerm f).trans (liftStab τ)) = f.1 := by
            funext m
            change f₀ (liftStab τ (fiberPerm f m)) = f.1 m
            have h2 := congrFun (hlift_fix τ) (fiberPerm f m)
            have h1 := congrFun (hfp f) m
            exact h2.trans h1
          have hfEq : (⟨f₀ ∘ ((fiberPerm f).trans (liftStab τ)),
              by rw [countOf_comp_perm, hf₀]⟩ : {g : Fin N → ZMod d // countOf g = u}) = f :=
            Subtype.ext hf1
          refine Prod.ext hfEq ?_
          funext ξ
          apply Equiv.ext
          intro x
          apply Subtype.ext
          change (liftStab τ) ((fiberPerm f) ((fiberPerm
            ⟨f₀ ∘ ((fiberPerm f).trans (liftStab τ)), _⟩).symm x.1)) = (τ ξ x).1
          have hfpEq : fiberPerm ⟨f₀ ∘ ((fiberPerm f).trans (liftStab τ)),
              by rw [countOf_comp_perm, hf₀]⟩ = fiberPerm f := congrArg fiberPerm hfEq
          rw [hfpEq, Equiv.apply_symm_apply, hlift_apply]
          rcases x with ⟨m, hm⟩
          subst hm
          rfl }
    exact Fintype.card_congr eTotal
  have hspec := Nat.multinomial_spec Finset.univ u.1
  rw [u.2] at hspec
  rw [Fintype.card_perm, Fintype.card_fin, hcardStab] at hbij
  have hpos : 0 < ∏ ξ : ZMod d, Nat.factorial (u.1 ξ) :=
    Finset.prod_pos fun ξ _ => Nat.factorial_pos _
  exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)

/-- The permutation-invariant basis vector `|S_u⟩ ∈ Sym^N(ℂ^d)` for `u ∈ WeightVec d N`. -/
noncomputable def symBasisVec {d N : ℕ} [NeZero d] (u : WeightVec d N) : symSpace d N :=
  ⟨WithLp.toLp 2 (fun f : Fin N → ZMod d => if countOf f = u then (1 : ℂ) else 0), by
    intro σ f
    change (if countOf (f ∘ σ) = u then (1 : ℂ) else 0) = if countOf f = u then 1 else 0
    rw [countOf_comp_perm]⟩

@[simp]
theorem symBasisVec_coe_apply {d N : ℕ} [NeZero d] (u : WeightVec d N)
    (f : Fin N → ZMod d) :
    ((symBasisVec u : MultiQuditSpace d N) f) = if countOf f = u then 1 else 0 := by
  rfl

/-- Orthogonality and multinomial norm squared `⟨S_u | S_v⟩ = δ_{u,v} * multinomial(u)`. -/
theorem inner_symBasisVec {d N : ℕ} [NeZero d] (u v : WeightVec d N) :
    ⟪symBasisVec u, symBasisVec v⟫_ℂ =
      if u = v then (Nat.multinomial Finset.univ u.1 : ℂ) else 0 := by
  change ⟪(symBasisVec u : MultiQuditSpace d N), (symBasisVec v : MultiQuditSpace d N)⟫_ℂ = _
  rw [PiLp.inner_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, symBasisVec_coe_apply]
    have hsum :
        ∑ f : Fin N → ZMod d,
          ⟪(if countOf f = u then (1 : ℂ) else 0),
            (if countOf f = u then (1 : ℂ) else 0)⟫_ℂ =
          ((Finset.univ.filter fun f : Fin N → ZMod d => countOf f = u).card : ℂ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      split_ifs <;> simp
    rw [hsum, card_filter_countOf_eq]
  · simp only [huv, ↓reduceIte, symBasisVec_coe_apply]
    refine Finset.sum_eq_zero fun f _ => ?_
    by_cases hfu : countOf f = u
    · simp [hfu, huv]
    · simp only [hfu, ↓reduceIte, inner_zero_left]

theorem symBasisVec_norm_sq {d N : ℕ} [NeZero d] (u : WeightVec d N) :
    ‖symBasisVec u‖ ^ 2 = (Nat.multinomial Finset.univ u.1 : ℝ) := by
  have h := inner_symBasisVec u u
  simp only [↓reduceIte] at h
  have h0 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (symBasisVec u)
  rw [h] at h0
  exact Complex.ofReal_injective (by simpa using h0.symm)

/-- The canonical basis `{|S_u⟩}` of `Sym^N(ℂ^d)` indexed by `WeightVec d N`. -/
noncomputable def symBasis (d N : ℕ) [NeZero d] :
    Module.Basis (WeightVec d N) ℂ (symSpace d N) :=
  Module.Basis.mk
    (v := symBasisVec)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hsum u
      have h0 := congrArg (fun w : symSpace d N => ⟪symBasisVec u, w⟫_ℂ) hsum
      simp only [inner_zero_right, inner_sum, inner_smul_right, inner_symBasisVec] at h0
      rw [Finset.sum_eq_single u] at h0
      · simp only [↓reduceIte] at h0
        have hpos : (Nat.multinomial Finset.univ u.1 : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.multinomial_pos _ _))
        exact (mul_eq_zero.mp h0).resolve_right hpos
      · intro v _ hvu
        simp [Ne.symm hvu]
      · intro hu'
        exact absurd (Finset.mem_univ _) hu')
    (by
      intro ψ _
      choose rep hrep using fun u : WeightVec d N => exists_fun_countOf_eq u
      have hψ : ψ = ∑ u : WeightVec d N, ((ψ : MultiQuditSpace d N) (rep u)) • symBasisVec u := by
        apply Subtype.ext
        ext f
        have hval : ∀ s : Finset (WeightVec d N),
            ((∑ u ∈ s, ((ψ : MultiQuditSpace d N) (rep u)) • symBasisVec u : symSpace d N) :
              MultiQuditSpace d N) f =
            ∑ u ∈ s, ((ψ : MultiQuditSpace d N) (rep u)) *
              ((symBasisVec u : MultiQuditSpace d N) f) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            change ((ψ : MultiQuditSpace d N) (rep a)) * ((symBasisVec a : MultiQuditSpace d N) f) +
              ((∑ u ∈ s, ((ψ : MultiQuditSpace d N) (rep u)) • symBasisVec u : symSpace d N) :
                MultiQuditSpace d N) f = _
            rw [ih]
        rw [hval]
        simp only [symBasisVec_coe_apply]
        rw [Finset.sum_eq_single (countOf f)]
        · simp only [↓reduceIte, mul_one]
          obtain ⟨σ, hσ⟩ := countOf_eq_imp_exists_perm (hrep (countOf f))
          have hsym := ψ.2 σ (rep (countOf f))
          rw [hσ] at hsym
          exact hsym
        · intro u _ hne
          simp [Ne.symm hne]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hψ]
      exact Submodule.sum_mem _ fun u _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩))

@[simp]
theorem symBasis_apply {d N : ℕ} [NeZero d] (u : WeightVec d N) :
    symBasis d N u = symBasisVec u := by
  simp [symBasis]

theorem symBasis_repr_apply {d N : ℕ} [NeZero d] (ψ : symSpace d N) (u : WeightVec d N) :
    (symBasis d N).repr ψ u =
      ⟪symBasisVec u, ψ⟫_ℂ / (Nat.multinomial Finset.univ u.1 : ℂ) := by
  have hsum : ψ = ∑ v : WeightVec d N, (symBasis d N).repr ψ v • symBasisVec v := by
    simpa [symBasis_apply] using ((symBasis d N).sum_repr ψ).symm
  have h0 := congrArg (fun w : symSpace d N => ⟪symBasisVec u, w⟫_ℂ) hsum
  simp only [inner_sum, inner_smul_right, inner_symBasisVec] at h0
  rw [Finset.sum_eq_single u] at h0
  · simp only [↓reduceIte] at h0
    have hpos : (Nat.multinomial Finset.univ u.1 : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.multinomial_pos _ _))
    rw [h0, mul_div_cancel_right₀ _ hpos]
  · intro v _ hvu
    simp [Ne.symm hvu]
  · intro hu
    exact absurd (Finset.mem_univ _) hu

theorem finrank_symSpace (d N : ℕ) [NeZero d] :
    Module.finrank ℂ (symSpace d N) = Nat.choose (N + d - 1) N := by
  rw [Module.finrank_eq_card_basis (symBasis d N), card_weightVec]

/-! ### Tensor-power group representation and Lie-algebra derivation operators -/

/-- `N`-fold tensor power linear operator `M^{⊗ N}` on `(ℂ^d)^{⊗ N}`. -/
noncomputable def tensorPowerOp {d N : ℕ} [NeZero d] (M : Matrix (ZMod d) (ZMod d) ℂ) :
    MultiQuditSpace d N →ₗ[ℂ] MultiQuditSpace d N where
  toFun ψ := WithLp.toLp 2 fun f : Fin N → ZMod d =>
    ∑ g : Fin N → ZMod d, (∏ m : Fin N, M (f m) (g m)) * ψ g
  map_add' ψ φ := by
    ext f
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext f
    simp [Finset.mul_sum, mul_left_comm]

@[simp]
theorem tensorPowerOp_apply {d N : ℕ} [NeZero d] (M : Matrix (ZMod d) (ZMod d) ℂ)
    (ψ : MultiQuditSpace d N) (f : Fin N → ZMod d) :
    tensorPowerOp M ψ f = ∑ g : Fin N → ZMod d, (∏ m : Fin N, M (f m) (g m)) * ψ g := by
  rfl

theorem tensorPowerOp_mem_symSpace {d N : ℕ} [NeZero d] (M : Matrix (ZMod d) (ZMod d) ℂ)
    {ψ : MultiQuditSpace d N} (hψ : ψ ∈ symSpace d N) :
    tensorPowerOp M ψ ∈ symSpace d N := by
  intro σ f
  simp only [tensorPowerOp_apply]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (ZMod d))) _ _ fun g => ?_
  have hprod : ∏ m : Fin N, M (f (σ m)) (g m) =
      ∏ m : Fin N, M (f m) (g (σ.symm m)) := by
    refine Fintype.prod_equiv σ _ _ fun m => ?_
    simp
  have hg : ψ (g ∘ σ.symm) = ψ g := hψ σ.symm g
  have harg : (Equiv.arrowCongr σ (Equiv.refl (ZMod d))) g = g ∘ σ.symm := by
    funext m
    simp [Equiv.arrowCongr]
  rw [harg]
  change (∏ m : Fin N, M (f (σ m)) (g m)) * ψ g =
    (∏ m : Fin N, M (f m) (g (σ.symm m))) * ψ (g ∘ σ.symm)
  rw [hprod, hg]

/-- Restriction of `M^{⊗ N}` to the symmetric subspace `Sym^N(ℂ^d)`. -/
noncomputable def symRepOp {d N : ℕ} [NeZero d] (M : Matrix (ZMod d) (ZMod d) ℂ) :
    symSpace d N →ₗ[ℂ] symSpace d N where
  toFun ψ := ⟨tensorPowerOp M ψ.1, tensorPowerOp_mem_symSpace M ψ.2⟩
  map_add' ψ φ := Subtype.ext (map_add (tensorPowerOp M) ψ.1 φ.1)
  map_smul' c ψ := Subtype.ext (map_smul (tensorPowerOp M) c ψ.1)

@[simp]
theorem symRepOp_coe_apply {d N : ℕ} [NeZero d] (M : Matrix (ZMod d) (ZMod d) ℂ)
    (ψ : symSpace d N) (f : Fin N → ZMod d) :
    ((symRepOp M ψ : MultiQuditSpace d N) f) =
      ∑ g : Fin N → ZMod d, (∏ m : Fin N, M (f m) (g m)) * (ψ : MultiQuditSpace d N) g := by
  rfl

theorem symRepOp_one {d N : ℕ} [NeZero d] :
    symRepOp (d := d) (N := N) (1 : Matrix (ZMod d) (ZMod d) ℂ) = LinearMap.id := by
  ext ψ f
  simp only [symRepOp_coe_apply, LinearMap.id_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single f]
  · simp
  · intro g _ hgf
    have hex : ∃ m : Fin N, f m ≠ g m := by
      by_contra h
      push Not at h
      exact hgf (funext h).symm
    obtain ⟨m, hm⟩ := hex
    have hprod : ∏ i : Fin N, (if f i = g i then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])
    simp [hprod]
  · intro hf
    exact absurd (Finset.mem_univ _) hf

theorem symRepOp_mul {d N : ℕ} [NeZero d] (M₁ M₂ : Matrix (ZMod d) (ZMod d) ℂ) :
    symRepOp (d := d) (N := N) (M₁ * M₂) = (symRepOp M₁).comp (symRepOp M₂) := by
  ext ψ f
  simp only [symRepOp_coe_apply, LinearMap.comp_apply, Matrix.mul_apply]
  have h1 : ∀ g : Fin N → ZMod d,
      ∏ m : Fin N, ∑ k : ZMod d, M₁ (f m) k * M₂ k (g m) =
        ∑ h : Fin N → ZMod d, ∏ m : Fin N, (M₁ (f m) (h m) * M₂ (h m) (g m)) := fun g =>
    Fintype.prod_sum (fun m k => M₁ (f m) k * M₂ k (g m))
  simp_rw [h1, Finset.prod_mul_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

theorem symRepOp_smul {d N : ℕ} [NeZero d] (c : ℂ) (M : Matrix (ZMod d) (ZMod d) ℂ) :
    symRepOp (d := d) (N := N) (c • M) = c ^ N • symRepOp M := by
  ext ψ f
  simp only [symRepOp_coe_apply, LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    SetLike.val_smul, PiLp.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

theorem inner_symRepOp_left {d N : ℕ} [NeZero d] (M : Matrix (ZMod d) (ZMod d) ℂ)
    (ψ φ : symSpace d N) :
    ⟪symRepOp M ψ, φ⟫_ℂ = ⟪ψ, symRepOp Mᴴ φ⟫_ℂ := by
  change ⟪(symRepOp M ψ : MultiQuditSpace d N), (φ : MultiQuditSpace d N)⟫_ℂ =
    ⟪(ψ : MultiQuditSpace d N), (symRepOp Mᴴ φ : MultiQuditSpace d N)⟫_ℂ
  simp only [PiLp.inner_apply, symRepOp_coe_apply, RCLike.inner_apply, map_sum, map_mul,
    map_prod, Matrix.conjTranspose_apply, Complex.star_def]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun f _ => ?_
  ring

/-- The irreducible representation `π_{d;N}` of `SU(d)` on `Sym^N(ℂ^d)`. -/
noncomputable def symSUdRep (d N : ℕ) [NeZero d] :
    Representation ℂ (Matrix.specialUnitaryGroup (ZMod d) ℂ) (symSpace d N) where
  toFun U := symRepOp U.1
  map_one' := by rw [Submonoid.coe_one, symRepOp_one]; rfl
  map_mul' U₁ U₂ := by rw [Submonoid.coe_mul, symRepOp_mul]; rfl

@[simp]
theorem symSUdRep_apply {d N : ℕ} [NeZero d] (U : Matrix.specialUnitaryGroup (ZMod d) ℂ) :
    symSUdRep d N U = symRepOp U.1 := by
  rfl

/-- Faithful `d`-dimensional representation matrix `ρ_z(g)` of
`HW(d) = TauCeti.HeisenbergGroup (ZMod d)`. -/
noncomputable def hwMatrix (d : ℕ) [NeZero d] (z : (ZMod d)ˣ)
    (g : TauCeti.HeisenbergGroup (ZMod d)) : Matrix (ZMod d) (ZMod d) ℂ :=
  WeylHeisenberg.rootOfUnity (g.z * z.1) • Matrix.weylHeisenberg g.y (g.x * z.1)

theorem hwMatrix_def (d : ℕ) [NeZero d] (z : (ZMod d)ˣ)
    (g : TauCeti.HeisenbergGroup (ZMod d)) :
    hwMatrix d z g =
      WeylHeisenberg.rootOfUnity (g.z * z.1) • Matrix.weylHeisenberg g.y (g.x * z.1) := by
  rfl

theorem hwMatrix_one (d : ℕ) [NeZero d] (z : (ZMod d)ˣ) :
    hwMatrix d z 1 = 1 := by
  simp [hwMatrix, TauCeti.HeisenbergGroup.one_x, TauCeti.HeisenbergGroup.one_y,
    TauCeti.HeisenbergGroup.one_z, WeylHeisenberg.rootOfUnity_zero,
    Matrix.weylHeisenberg_zero_zero]

theorem hwMatrix_mul (d : ℕ) [NeZero d] (z : (ZMod d)ˣ)
    (g h : TauCeti.HeisenbergGroup (ZMod d)) :
    hwMatrix d z (g * h) = hwMatrix d z g * hwMatrix d z h := by
  simp only [hwMatrix, TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
    TauCeti.HeisenbergGroup.mul_z, smul_mul_smul_comm, Matrix.weylHeisenberg_mul, smul_smul]
  rw [← WeylHeisenberg.rootOfUnity_add, ← WeylHeisenberg.rootOfUnity_add]
  congr 1
  · congr 1
    ring
  · rw [add_mul]

/-- The faithful `d`-dimensional irrep `ρ_z` of `HW(d)` on `QuditSpace d`. -/
noncomputable def hwRep (d : ℕ) [NeZero d] (z : (ZMod d)ˣ) :
    Representation ℂ (TauCeti.HeisenbergGroup (ZMod d)) (QuditSpace d) where
  toFun g := Matrix.toEuclideanLin (hwMatrix d z g)
  map_one' := by
    rw [hwMatrix_one]
    exact Matrix.toLin_one (v₁ := (EuclideanSpace.basisFun (ZMod d) ℂ).toBasis)
  map_mul' g h := by
    rw [hwMatrix_mul]
    exact Matrix.toLin_mul (v₁ := (EuclideanSpace.basisFun (ZMod d) ℂ).toBasis)
      (v₂ := (EuclideanSpace.basisFun (ZMod d) ℂ).toBasis)
      (v₃ := (EuclideanSpace.basisFun (ZMod d) ℂ).toBasis) (hwMatrix d z g) (hwMatrix d z h)

@[simp]
theorem hwRep_apply (d : ℕ) [NeZero d] (z : (ZMod d)ˣ)
    (g : TauCeti.HeisenbergGroup (ZMod d)) :
    hwRep d z g = Matrix.toEuclideanLin (hwMatrix d z g) := by
  rfl

/-- Restriction `π_{d;N}|_{HW(d)}` of `π_{d;N}` via `ρ_1`. -/
noncomputable def symHWRep (d N : ℕ) [NeZero d] :
    Representation ℂ (TauCeti.HeisenbergGroup (ZMod d)) (symSpace d N) where
  toFun g := symRepOp (hwMatrix d 1 g)
  map_one' := by rw [hwMatrix_one, symRepOp_one]; rfl
  map_mul' g h := by rw [hwMatrix_mul, symRepOp_mul]; rfl

@[simp]
theorem symHWRep_apply {d N : ℕ} [NeZero d] (g : TauCeti.HeisenbergGroup (ZMod d)) :
    symHWRep d N g = symRepOp (hwMatrix d 1 g) := by
  rfl

/-- Symmetric-space shift operator `X̄_d = X_d^{⊗ N}`. -/
noncomputable def opX (d N : ℕ) [NeZero d] : symSpace d N →ₗ[ℂ] symSpace d N :=
  symRepOp (Matrix.quditShift d)

/-- Symmetric-space phase operator `Z̄_d = Z_d^{⊗ N}`. -/
noncomputable def opZ (d N : ℕ) [NeZero d] : symSpace d N →ₗ[ℂ] symSpace d N :=
  symRepOp (Matrix.quditPhase d)

theorem opX_def (d N : ℕ) [NeZero d] : opX d N = symRepOp (Matrix.quditShift d) := by rfl
theorem opZ_def (d N : ℕ) [NeZero d] : opZ d N = symRepOp (Matrix.quditPhase d) := by rfl

/-! ### Lie algebra representation `dπ_{d;N}` and `su(d)` error basis -/

/-- The tensor-product Lie-algebra derivation `G̃ = ∑_m I^{⊗ m} ⊗ G ⊗ I^{⊗ (N-1-m)}`
on `(ℂ^d)^{⊗ N}`. -/
noncomputable def tensorDerivation {d N : ℕ} [NeZero d] (G : Matrix (ZMod d) (ZMod d) ℂ) :
    MultiQuditSpace d N →ₗ[ℂ] MultiQuditSpace d N where
  toFun ψ := WithLp.toLp 2 fun f : Fin N → ZMod d =>
    ∑ m : Fin N, ∑ x : ZMod d, G (f m) x * ψ (Function.update f m x)
  map_add' ψ φ := by
    ext f
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext f
    simp [Finset.mul_sum, mul_left_comm]

@[simp]
theorem tensorDerivation_apply {d N : ℕ} [NeZero d] (G : Matrix (ZMod d) (ZMod d) ℂ)
    (ψ : MultiQuditSpace d N) (f : Fin N → ZMod d) :
    tensorDerivation G ψ f =
      ∑ m : Fin N, ∑ x : ZMod d, G (f m) x * ψ (Function.update f m x) := by
  rfl

theorem tensorDerivation_mem_symSpace {d N : ℕ} [NeZero d] (G : Matrix (ZMod d) (ZMod d) ℂ)
    {ψ : MultiQuditSpace d N} (hψ : ψ ∈ symSpace d N) :
    tensorDerivation G ψ ∈ symSpace d N := by
  intro σ f
  simp only [tensorDerivation_apply]
  refine Fintype.sum_equiv σ _ _ fun m => Finset.sum_congr rfl fun x _ => ?_
  have hupd : Function.update (f ∘ σ) m x = (Function.update f (σ m) x) ∘ σ := by
    funext i
    by_cases hi : i = m
    · subst hi; simp
    · have hσi : σ i ≠ σ m := fun h => hi (σ.injective h)
      simp [Function.update, hi, hσi]
  change G (f (σ m)) x * ψ (Function.update (f ∘ σ) m x) =
    G (f (σ m)) x * ψ (Function.update f (σ m) x)
  rw [hupd, hψ σ (Function.update f (σ m) x)]

/-- Lie-algebra representation operator `G̃ = dπ_{d;N}(G)` on `Sym^N(ℂ^d)`. -/
noncomputable def lieDerivation {d N : ℕ} [NeZero d] (G : Matrix (ZMod d) (ZMod d) ℂ) :
    symSpace d N →ₗ[ℂ] symSpace d N where
  toFun ψ := ⟨tensorDerivation G ψ.1, tensorDerivation_mem_symSpace G ψ.2⟩
  map_add' ψ φ := Subtype.ext (map_add (tensorDerivation G) ψ.1 φ.1)
  map_smul' c ψ := Subtype.ext (map_smul (tensorDerivation G) c ψ.1)

@[simp]
theorem lieDerivation_coe_apply {d N : ℕ} [NeZero d] (G : Matrix (ZMod d) (ZMod d) ℂ)
    (ψ : symSpace d N) (f : Fin N → ZMod d) :
    ((lieDerivation G ψ : MultiQuditSpace d N) f) =
      ∑ m : Fin N, ∑ x : ZMod d,
        G (f m) x * (ψ : MultiQuditSpace d N) (Function.update f m x) := by
  rfl

theorem lieDerivation_add {d N : ℕ} [NeZero d] (G H : Matrix (ZMod d) (ZMod d) ℂ) :
    lieDerivation (d := d) (N := N) (G + H) = lieDerivation G + lieDerivation H := by
  ext ψ f
  simp [add_mul, Finset.sum_add_distrib]

theorem lieDerivation_smul {d N : ℕ} [NeZero d] (c : ℂ) (G : Matrix (ZMod d) (ZMod d) ℂ) :
    lieDerivation (d := d) (N := N) (c • G) = c • lieDerivation G := by
  ext ψ f
  simp [Finset.mul_sum, mul_assoc]

theorem inner_lieDerivation_left {d N : ℕ} [NeZero d] (G : Matrix (ZMod d) (ZMod d) ℂ)
    (ψ φ : symSpace d N) :
    ⟪lieDerivation G ψ, φ⟫_ℂ = ⟪ψ, lieDerivation Gᴴ φ⟫_ℂ := by
  change ⟪(lieDerivation G ψ : MultiQuditSpace d N), (φ : MultiQuditSpace d N)⟫_ℂ =
    ⟪(ψ : MultiQuditSpace d N), (lieDerivation Gᴴ φ : MultiQuditSpace d N)⟫_ℂ
  simp only [PiLp.inner_apply, lieDerivation_coe_apply, RCLike.inner_apply, map_sum, map_mul,
    Matrix.conjTranspose_apply, Complex.star_def]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  let swap : (Fin N → ZMod d) × ZMod d ≃ (Fin N → ZMod d) × ZMod d :=
    { toFun := fun p => (Function.update p.1 m p.2, p.1 m)
      invFun := fun p => (Function.update p.1 m p.2, p.1 m)
      left_inv := fun ⟨f, x⟩ => Prod.ext (by ext i; by_cases h : i = m <;> simp [h]) (by simp)
      right_inv := fun ⟨f, x⟩ => Prod.ext (by ext i; by_cases h : i = m <;> simp [h]) (by simp) }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv swap _ _ fun ⟨f, x⟩ => ?_
  have h1 : Function.update (Function.update f m x) m (f m) = f := by
    ext i; by_cases h : i = m <;> simp [h]
  dsimp only [swap, Equiv.coe_fn_mk]
  rw [Function.update_self, h1]
  ring

/-- Single-qudit symmetric dit-flip matrix `S_d^{(j,k)} = |j⟩⟨k| + |k⟩⟨j|`. -/
def matS {d : ℕ} (j k : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.of fun r c => (if r = j ∧ c = k then 1 else 0) + (if r = k ∧ c = j then 1 else 0)

/-- Single-qudit antisymmetric dit-and-phase-flip matrix `A_d^{(j,k)} = -i|j⟩⟨k| + i|k⟩⟨j|`. -/
def matA {d : ℕ} (j k : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.of fun r c =>
    (if r = j ∧ c = k then -Complex.I else 0) + (if r = k ∧ c = j then Complex.I else 0)

/-- Single-qudit phase-flip matrix `D_d^{(ℓ)} = |ℓ⟩⟨ℓ| - |ℓ+1⟩⟨ℓ+1|`. -/
def matD {d : ℕ} (l : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.of fun r c =>
    (if r = l ∧ c = l then 1 else 0) - (if r = l + 1 ∧ c = l + 1 then 1 else 0)

@[simp]
theorem matS_apply {d : ℕ} (j k r c : ZMod d) :
    matS j k r c = (if r = j ∧ c = k then 1 else 0) + (if r = k ∧ c = j then 1 else 0) := by
  rfl

@[simp]
theorem matA_apply {d : ℕ} (j k r c : ZMod d) :
    matA j k r c =
      (if r = j ∧ c = k then -Complex.I else 0) + (if r = k ∧ c = j then Complex.I else 0) := by
  rfl

@[simp]
theorem matD_apply {d : ℕ} (l r c : ZMod d) :
    matD l r c =
      (if r = l ∧ c = l then 1 else 0) - (if r = l + 1 ∧ c = l + 1 then 1 else 0) := by
  rfl

theorem matS_conjTranspose {d : ℕ} (j k : ZMod d) : (matS j k)ᴴ = matS j k := by
  ext r c
  simp only [Matrix.conjTranspose_apply, matS_apply, star_add, apply_ite star, star_one, star_zero]
  rw [add_comm]
  congr 1 <;> exact if_congr (by exact and_comm) rfl rfl

theorem matA_conjTranspose {d : ℕ} (j k : ZMod d) : (matA j k)ᴴ = matA j k := by
  ext r c
  simp only [Matrix.conjTranspose_apply, matA_apply, star_add, apply_ite star, star_neg,
    Complex.star_def, Complex.conj_I, neg_neg, star_zero]
  rw [add_comm]
  congr 1 <;> exact if_congr (by exact and_comm) rfl rfl

theorem matD_conjTranspose {d : ℕ} (l : ZMod d) : (matD l)ᴴ = matD l := by
  ext r c
  simp only [Matrix.conjTranspose_apply, matD_apply, star_sub]
  by_cases h1 : c = l <;> by_cases h2 : r = l <;>
    by_cases h3 : c = l + 1 <;> by_cases h4 : r = l + 1 <;>
    simp [h1, h2, h3, h4]

/-- Symmetric-space dit-flip operator `S̃_d^{(j,k)}`. -/
noncomputable def opS {d N : ℕ} [NeZero d] (j k : ZMod d) :
    symSpace d N →ₗ[ℂ] symSpace d N :=
  lieDerivation (matS j k)

/-- Symmetric-space combined dit-and-phase-flip operator `Ã_d^{(j,k)}`. -/
noncomputable def opA {d N : ℕ} [NeZero d] (j k : ZMod d) :
    symSpace d N →ₗ[ℂ] symSpace d N :=
  lieDerivation (matA j k)

/-- Symmetric-space phase-flip operator `D̃_d^{(ℓ)}`. -/
noncomputable def opD {d N : ℕ} [NeZero d] (l : ZMod d) :
    symSpace d N →ₗ[ℂ] symSpace d N :=
  lieDerivation (matD l)

theorem opS_def {d N : ℕ} [NeZero d] (j k : ZMod d) :
    opS (d := d) (N := N) j k = lieDerivation (matS j k) := by rfl

theorem opA_def {d N : ℕ} [NeZero d] (j k : ZMod d) :
    opA (d := d) (N := N) j k = lieDerivation (matA j k) := by rfl

theorem opD_def {d N : ℕ} [NeZero d] (l : ZMod d) :
    opD (d := d) (N := N) l = lieDerivation (matD l) := by rfl

theorem inner_opS_left {d N : ℕ} [NeZero d] (j k : ZMod d) (ψ φ : symSpace d N) :
    ⟪opS j k ψ, φ⟫_ℂ = ⟪ψ, opS j k φ⟫_ℂ := by
  simpa [opS, matS_conjTranspose] using inner_lieDerivation_left (matS j k) ψ φ

theorem inner_opA_left {d N : ℕ} [NeZero d] (j k : ZMod d) (ψ φ : symSpace d N) :
    ⟪opA j k ψ, φ⟫_ℂ = ⟪ψ, opA j k φ⟫_ℂ := by
  simpa [opA, matA_conjTranspose] using inner_lieDerivation_left (matA j k) ψ φ

theorem inner_opD_left {d N : ℕ} [NeZero d] (l : ZMod d) (ψ φ : symSpace d N) :
    ⟪opD l ψ, φ⟫_ℂ = ⟪ψ, opD l φ⟫_ℂ := by
  simpa [opD, matD_conjTranspose] using inner_lieDerivation_left (matD l) ψ φ

/-- The basis `B_E` of error operators `{I, S̃^{(j,k)}, Ã^{(j,k)}, D̃^{(ℓ)}}` on `Sym^N(ℂ^d)`. -/
def errorBasis (d N : ℕ) [NeZero d] : Set (symSpace d N →ₗ[ℂ] symSpace d N) :=
  {LinearMap.id} ∪
  {E | ∃ p q : ℕ, p < q ∧ q < d ∧ E = opS (p : ZMod d) (q : ZMod d)} ∪
  {E | ∃ p q : ℕ, p < q ∧ q < d ∧ E = opA (p : ZMod d) (q : ZMod d)} ∪
  {E | ∃ l : ℕ, l + 1 < d ∧ E = opD (l : ZMod d)}

theorem id_mem_errorBasis (d N : ℕ) [NeZero d] :
    (LinearMap.id : symSpace d N →ₗ[ℂ] symSpace d N) ∈ errorBasis d N :=
  Or.inl (Or.inl (Or.inl rfl))

theorem opS_mem_errorBasis {d N : ℕ} [NeZero d] {p q : ℕ} (hpq : p < q) (hq : q < d) :
    opS (d := d) (N := N) (p : ZMod d) (q : ZMod d) ∈ errorBasis d N :=
  Or.inl (Or.inl (Or.inr ⟨p, q, hpq, hq, rfl⟩))

theorem opA_mem_errorBasis {d N : ℕ} [NeZero d] {p q : ℕ} (hpq : p < q) (hq : q < d) :
    opA (d := d) (N := N) (p : ZMod d) (q : ZMod d) ∈ errorBasis d N :=
  Or.inl (Or.inr ⟨p, q, hpq, hq, rfl⟩)

theorem opD_mem_errorBasis {d N : ℕ} [NeZero d] {l : ℕ} (hl : l + 1 < d) :
    opD (d := d) (N := N) (l : ZMod d) ∈ errorBasis d N :=
  Or.inr ⟨l, hl, rfl⟩

theorem mem_errorBasis_iff {d N : ℕ} [NeZero d] {E : symSpace d N →ₗ[ℂ] symSpace d N} :
    E ∈ errorBasis d N ↔
      E = LinearMap.id ∨
      (∃ p q : ℕ, p < q ∧ q < d ∧ E = opS (p : ZMod d) (q : ZMod d)) ∨
      (∃ p q : ℕ, p < q ∧ q < d ∧ E = opA (p : ZMod d) (q : ZMod d)) ∨
      (∃ l : ℕ, l + 1 < d ∧ E = opD (l : ZMod d)) := by
  simp only [errorBasis, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, or_assoc]

/-! ### Codes, Knill–Laflamme conditions, sparsity, DPI, SDPI, and QF1–QF3 -/

/-- A qudit code `C : ℂ^d →ₗᵢ Sym^N(ℂ^d)` satisfying the Heisenberg–Weyl covariance
relations `Z̄_d |0̄⟩ = |0̄⟩` and `X̄_d |k̄⟩ = |(k+1)̄⟩`. -/
def IsQuditCode {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) : Prop :=
  opZ d N (C (logicalKet 0)) = C (logicalKet 0) ∧
    ∀ k : ZMod d, opX d N (C (logicalKet k)) = C (logicalKet (k + 1))

theorem isQuditCode_iff {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) :
    IsQuditCode C ↔
      opZ d N (C (logicalKet 0)) = C (logicalKet 0) ∧
        ∀ k : ZMod d, opX d N (C (logicalKet k)) = C (logicalKet (k + 1)) := by
  rfl

/-- Knill–Laflamme quantum error-correcting code condition on the error basis `errorBasis d N`. -/
def IsQECC {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) : Prop :=
  ∀ E₁ ∈ errorBasis d N, ∀ E₂ ∈ errorBasis d N,
    ∃ c : ℂ, ∀ i j : ZMod d,
      ⟪E₁ (C (logicalKet i)), E₂ (C (logicalKet j))⟫_ℂ =
        c * ⟪C (logicalKet i), C (logicalKet j)⟫_ℂ

theorem isQECC_iff {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) :
    IsQECC C ↔
      ∀ E₁ ∈ errorBasis d N, ∀ E₂ ∈ errorBasis d N,
        ∃ c : ℂ, ∀ i j : ZMod d,
          ⟪E₁ (C (logicalKet i)), E₂ (C (logicalKet j))⟫_ℂ =
            c * (if i = j then 1 else 0) := by
  simp only [IsQECC, LinearIsometry.inner_map_map, inner_logicalKet]

/-- Choice of `S̃` or `Ã` operator type (`Γ, Υ ∈ {S, A}`). -/
inductive FlipKind
  | sym
  | antisym
  deriving DecidableEq

/-- Operator associated with a `FlipKind` and index pair `(p, q)`. -/
noncomputable def flipOp {d N : ℕ} [NeZero d] :
    FlipKind → ZMod d → ZMod d → (symSpace d N →ₗ[ℂ] symSpace d N)
  | .sym, p, q => opS p q
  | .antisym, p, q => opA p q

@[simp]
theorem flipOp_sym {d N : ℕ} [NeZero d] (p q : ZMod d) :
    flipOp (d := d) (N := N) .sym p q = opS p q := by rfl

@[simp]
theorem flipOp_antisym {d N : ℕ} [NeZero d] (p q : ZMod d) :
    flipOp (d := d) (N := N) .antisym p q = opA p q := by rfl

/-- Reduced condition `(C1)` from Theorem 5 (`ms.tex:334`). -/
def CondC1 {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) : Prop :=
  ∀ (i j : ZMod d), i ≠ j → ∀ n : ℕ, 1 ≤ n → n ≤ (d - 1) / 2 →
    ⟪C (logicalKet i), opS (0 : ZMod d) (n : ZMod d) (C (logicalKet j))⟫_ℂ = 0

theorem condC1_iff {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) :
    CondC1 C ↔
      ∀ (i j : ZMod d), i ≠ j → ∀ n : ℕ, 1 ≤ n → n ≤ (d - 1) / 2 →
        ⟪C (logicalKet i), opS (0 : ZMod d) (n : ZMod d) (C (logicalKet j))⟫_ℂ = 0 := by
  rfl

/-- Reduced condition `(C2)` from Theorem 5 (`ms.tex:335`), parameterized by pairs `(p,q),(r,s)`. -/
def CondC2Pair {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N)
    (Γ Υ : FlipKind) (p q r s : ℕ) : Prop :=
  ∃ c : ℂ, ∀ i j : ZMod d,
    ⟪flipOp Γ (p : ZMod d) (q : ZMod d) (C (logicalKet i)),
      flipOp Υ (r : ZMod d) (s : ZMod d) (C (logicalKet j))⟫_ℂ =
      if i = j then c else 0

theorem condC2Pair_iff {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N)
    (Γ Υ : FlipKind) (p q r s : ℕ) :
    CondC2Pair C Γ Υ p q r s ↔
      ∃ c : ℂ, ∀ i j : ZMod d,
        ⟪flipOp Γ (p : ZMod d) (q : ZMod d) (C (logicalKet i)),
          flipOp Υ (r : ZMod d) (s : ZMod d) (C (logicalKet j))⟫_ℂ =
          if i = j then c else 0 := by
  rfl

/-- Full reduced condition `(C2)` from Theorem 5 (`ms.tex:335`). -/
def CondC2 {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) : Prop :=
  ∀ (Γ Υ : FlipKind) (p q r s : ℕ), p < q → q < d → r < s → s < d →
    CondC2Pair C Γ Υ p q r s

theorem condC2_iff {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) :
    CondC2 C ↔
      ∀ (Γ Υ : FlipKind) (p q r s : ℕ), p < q → q < d → r < s → s < d →
        CondC2Pair C Γ Υ p q r s := by
  rfl

/-- Reduced condition `(C3)` from Theorem 5 (`ms.tex:336`). -/
def CondC3 {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) : Prop :=
  ∃ c : ℂ, ∀ k : ZMod d,
    ⟪C (logicalKet k), opD ((d - 2 : ℕ) : ZMod d) (C (logicalKet k))⟫_ℂ = c

theorem condC3_iff {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) :
    CondC3 C ↔
      ∃ c : ℂ, ∀ k : ZMod d,
        ⟪C (logicalKet k), opD ((d - 2 : ℕ) : ZMod d) (C (logicalKet k))⟫_ℂ = c := by
  rfl

/-- Reduced condition `(C4)` from Theorem 5 (`ms.tex:337`). -/
def CondC4 {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) : Prop :=
  ∀ l : ℕ, l + 1 < d → ∃ c : ℂ, ∀ k : ZMod d,
    ⟪opD (l : ZMod d) (C (logicalKet k)),
      opD ((d - 2 : ℕ) : ZMod d) (C (logicalKet k))⟫_ℂ = c

theorem condC4_iff {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) :
    CondC4 C ↔
      ∀ l : ℕ, l + 1 < d → ∃ c : ℂ, ∀ k : ZMod d,
        ⟪opD (l : ZMod d) (C (logicalKet k)),
          opD ((d - 2 : ℕ) : ZMod d) (C (logicalKet k))⟫_ℂ = c := by
  rfl

/-- Repair condition `(C5)` (off-diagonal mixed dit-flip/phase-flip condition `KL5`). -/
def CondC5 {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) : Prop :=
  ∀ (Γ : FlipKind) (p q l : ℕ), p < q → q < d → l + 1 < d →
    ∀ i j : ZMod d, i ≠ j →
      ⟪flipOp Γ (p : ZMod d) (q : ZMod d) (C (logicalKet i)),
        opD (l : ZMod d) (C (logicalKet j))⟫_ℂ = 0

theorem condC5_iff {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) :
    CondC5 C ↔
      ∀ (Γ : FlipKind) (p q l : ℕ), p < q → q < d → l + 1 < d →
        ∀ i j : ZMod d, i ≠ j →
          ⟪flipOp Γ (p : ZMod d) (q : ZMod d) (C (logicalKet i)),
            opD (l : ZMod d) (C (logicalKet j))⟫_ℂ = 0 := by
  rfl

/-- Weighted modular sum `⨁_ξ ξ u_ξ ∈ ZMod d` of a weight vector `u`. -/
def weightedSum {d N : ℕ} [NeZero d] (u : WeightVec d N) : ZMod d :=
  ∑ ξ : ZMod d, ξ * (u.1 ξ : ZMod d)

theorem weightedSum_def {d N : ℕ} [NeZero d] (u : WeightVec d N) :
    weightedSum u = ∑ ξ : ZMod d, ξ * (u.1 ξ : ZMod d) := by
  rfl

/-- The subset `U_{d,N,ν}` of weight vectors with modular weighted sum `ν`. -/
def Uset (d N : ℕ) [NeZero d] (ν : ZMod d) : Set (WeightVec d N) :=
  {u | weightedSum u = ν}

@[simp]
theorem mem_Uset_iff {d N : ℕ} [NeZero d] {ν : ZMod d} {u : WeightVec d N} :
    u ∈ Uset d N ν ↔ weightedSum u = ν := by
  rfl

/-- Cyclic shift of a weight vector: `(shiftWeight u δ) ξ = u (ξ - δ)`. -/
def shiftWeight {d N : ℕ} [NeZero d] (u : WeightVec d N) (δ : ZMod d) : WeightVec d N :=
  ⟨fun ξ => u.1 (ξ - δ),
    (Fintype.sum_equiv (Equiv.subRight δ) (fun ξ => u.1 (ξ - δ)) u.1
      (fun _ => rfl)).trans u.2⟩

@[simp]
theorem shiftWeight_apply {d N : ℕ} [NeZero d] (u : WeightVec d N) (δ ξ : ZMod d) :
    (shiftWeight u δ).1 ξ = u.1 (ξ - δ) := by
  rfl

/-- `ℓ¹` distance between two weight vectors `∑_ξ |u_ξ - v_ξ|`. -/
def l1Dist {d N : ℕ} [NeZero d] (u v : WeightVec d N) : ℕ :=
  ∑ ξ : ZMod d, Int.natAbs ((u.1 ξ : ℤ) - (v.1 ξ : ℤ))

theorem l1Dist_def {d N : ℕ} [NeZero d] (u v : WeightVec d N) :
    l1Dist u v = ∑ ξ : ZMod d, Int.natAbs ((u.1 ξ : ℤ) - (v.1 ξ : ℤ)) := by
  rfl

/-- Support of a symmetric vector in the `{|S_u⟩}` basis. -/
def symSupport {d N : ℕ} [NeZero d] (ψ : symSpace d N) : Set (WeightVec d N) :=
  {u | (symBasis d N).repr ψ u ≠ 0}

@[simp]
theorem mem_symSupport_iff {d N : ℕ} [NeZero d] {ψ : symSpace d N} {u : WeightVec d N} :
    u ∈ symSupport ψ ↔ (symBasis d N).repr ψ u ≠ 0 := by
  rfl

/-- Sparsity of a qudit code (`ms.tex:362`, excluding the trivial diagonal `(u, 0) = (u', δ)`). -/
def IsSparse {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) : Prop :=
  symSupport (C (logicalKet 0)) ⊆ Uset d N 0 ∧
    ∀ u ∈ symSupport (C (logicalKet 0)), ∀ v ∈ symSupport (C (logicalKet 0)), ∀ δ : ZMod d,
      (u ≠ v ∨ δ ≠ 0) → 4 < l1Dist u (shiftWeight v δ)

theorem isSparse_iff {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) :
    IsSparse C ↔
      symSupport (C (logicalKet 0)) ⊆ Uset d N 0 ∧
        ∀ u ∈ symSupport (C (logicalKet 0)), ∀ v ∈ symSupport (C (logicalKet 0)), ∀ δ : ZMod d,
          (u ≠ v ∨ δ ≠ 0) → 4 < l1Dist u (shiftWeight v δ) := by
  rfl

/-- The set `V_{d,N}` of weight vectors with `v_1 ≡ … ≡ v_{d-1} (mod d)`. -/
def Vset (d N : ℕ) [NeZero d] : Set (WeightVec d N) :=
  {v | ∀ i j : ZMod d, i ≠ 0 → j ≠ 0 → (v.1 i : ZMod d) = (v.1 j : ZMod d)}

@[simp]
theorem mem_Vset_iff {d N : ℕ} [NeZero d] {v : WeightVec d N} :
    v ∈ Vset d N ↔ ∀ i j : ZMod d, i ≠ 0 → j ≠ 0 → (v.1 i : ZMod d) = (v.1 j : ZMod d) := by
  rfl

/-- The set `W_{d,N} = V_{d,N} ∩ U_{d,N,0}`. -/
def Wset (d N : ℕ) [NeZero d] : Set (WeightVec d N) :=
  Vset d N ∩ Uset d N 0

@[simp]
theorem mem_Wset_iff {d N : ℕ} [NeZero d] {v : WeightVec d N} :
    v ∈ Wset d N ↔ v ∈ Vset d N ∧ v ∈ Uset d N 0 := by
  rfl

/-- Permutation of a weight vector fixing index `0` and permuting nonzero indices via `σ`. -/
def permWeight {d N : ℕ} [NeZero d] (σ : Equiv.Perm (ZMod d)) (u : WeightVec d N) :
    WeightVec d N :=
  ⟨fun ξ => u.1 (σ ξ),
    (Fintype.sum_equiv σ (fun ξ => u.1 (σ ξ)) u.1 (fun _ => rfl)).trans u.2⟩

@[simp]
theorem permWeight_apply {d N : ℕ} [NeZero d] (σ : Equiv.Perm (ZMod d))
    (u : WeightVec d N) (ξ : ZMod d) :
    (permWeight σ u).1 ξ = u.1 (σ ξ) := by
  rfl

/-- Equivalence relation `R` on weight vectors: permutation of coordinates `1, …, d - 1`. -/
def permRel {d N : ℕ} [NeZero d] (u v : WeightVec d N) : Prop :=
  ∃ σ : Equiv.Perm (ZMod d), σ 0 = 0 ∧ v = permWeight σ u

theorem permRel_iff {d N : ℕ} [NeZero d] (u v : WeightVec d N) :
    permRel u v ↔ ∃ σ : Equiv.Perm (ZMod d), σ 0 = 0 ∧ v = permWeight σ u := by
  rfl

/-- The `S_{d-1}`-orbit `[v]_R` as a finite set of weight vectors. -/
def orbitR {d N : ℕ} [NeZero d] (v : WeightVec d N) : Finset (WeightVec d N) :=
  (Finset.univ.filter fun σ : Equiv.Perm (ZMod d) => σ 0 = 0).image fun σ => permWeight σ v

@[simp]
theorem mem_orbitR_iff {d N : ℕ} [NeZero d] {v w : WeightVec d N} :
    w ∈ orbitR v ↔ permRel v w := by
  simp only [orbitR, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, permRel]
  constructor
  · rintro ⟨σ, h0, rfl⟩
    exact ⟨σ, h0, rfl⟩
  · rintro ⟨σ, h0, rfl⟩
    exact ⟨σ, h0, rfl⟩

/-- Doubly permutation-invariant basis vector `||S_v⟩⟩ = ∑_{v' ∈ [v]_R} |S_{v'}⟩`. -/
noncomputable def dpiVec {d N : ℕ} [NeZero d] (v : WeightVec d N) : symSpace d N :=
  ∑ w ∈ orbitR v, symBasisVec w

theorem dpiVec_def {d N : ℕ} [NeZero d] (v : WeightVec d N) :
    dpiVec v = ∑ w ∈ orbitR v, symBasisVec w := by
  rfl

/-- Doubly symmetric subspace `DSym^N(ℂ^d) = span_ℂ { ||S_v⟩⟩ | v ∈ V_{d,N} }`. -/
noncomputable def dsymSpace (d N : ℕ) [NeZero d] : Submodule ℂ (symSpace d N) :=
  Submodule.span ℂ (dpiVec '' Vset d N)

theorem dsymSpace_def (d N : ℕ) [NeZero d] :
    dsymSpace d N = Submodule.span ℂ (dpiVec '' Vset d N) := by
  rfl

/-- A code is doubly permutation-invariant (DPI) if `|0̄⟩` is supported in `W_{d,N}`
and its `|S_u⟩` coefficients are constant on `S_{d-1}`-orbits. -/
def IsDPI {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) : Prop :=
  symSupport (C (logicalKet 0)) ⊆ Wset d N ∧
    ∀ (u : WeightVec d N) (σ : Equiv.Perm (ZMod d)), σ 0 = 0 →
      (symBasis d N).repr (C (logicalKet 0)) (permWeight σ u) =
        (symBasis d N).repr (C (logicalKet 0)) u

theorem isDPI_iff {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) :
    IsDPI C ↔
      symSupport (C (logicalKet 0)) ⊆ Wset d N ∧
        ∀ (u : WeightVec d N) (σ : Equiv.Perm (ZMod d)), σ 0 = 0 →
          (symBasis d N).repr (C (logicalKet 0)) (permWeight σ u) =
            (symBasis d N).repr (C (logicalKet 0)) u := by
  rfl

/-- A code is sparse and doubly permutation-invariant (SDPI). -/
def IsSDPI {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) : Prop :=
  IsSparse C ∧ IsDPI C

theorem isSDPI_iff {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) :
    IsSDPI C ↔ IsSparse C ∧ IsDPI C := by
  rfl

/-- Quadratic form `(QF1)`: `⟨d-1̄ | D̃_d^{(d-2)} | d-1̄⟩ = 0` (`ms.tex:418`). -/
def QF1 {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) : Prop :=
  ⟪C (logicalKet ((d - 1 : ℕ) : ZMod d)),
    opD ((d - 2 : ℕ) : ZMod d) (C (logicalKet ((d - 1 : ℕ) : ZMod d)))⟫_ℂ = 0

theorem qf1_iff {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) :
    QF1 C ↔
      ⟪C (logicalKet ((d - 1 : ℕ) : ZMod d)),
        opD ((d - 2 : ℕ) : ZMod d) (C (logicalKet ((d - 1 : ℕ) : ZMod d)))⟫_ℂ = 0 := by
  rfl

/-- Quadratic form `(QF2)`: `⟨0̄ | (D̃_d^{(d-2)})² | 0̄⟩ = ⟨d-1̄ | (D̃_d^{(d-2)})² | d-1̄⟩`. -/
def QF2 {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) : Prop :=
  ⟪opD ((d - 2 : ℕ) : ZMod d) (C (logicalKet 0)),
    opD ((d - 2 : ℕ) : ZMod d) (C (logicalKet 0))⟫_ℂ =
  ⟪opD ((d - 2 : ℕ) : ZMod d) (C (logicalKet ((d - 1 : ℕ) : ZMod d))),
    opD ((d - 2 : ℕ) : ZMod d) (C (logicalKet ((d - 1 : ℕ) : ZMod d)))⟫_ℂ

theorem qf2_iff {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) :
    QF2 C ↔
      ⟪opD ((d - 2 : ℕ) : ZMod d) (C (logicalKet 0)),
        opD ((d - 2 : ℕ) : ZMod d) (C (logicalKet 0))⟫_ℂ =
      ⟪opD ((d - 2 : ℕ) : ZMod d) (C (logicalKet ((d - 1 : ℕ) : ZMod d))),
        opD ((d - 2 : ℕ) : ZMod d) (C (logicalKet ((d - 1 : ℕ) : ZMod d)))⟫_ℂ := by
  rfl

/-- Quadratic form `(QF3)`: `⟨0̄ | (S̃_d^{(0,1)})² | 0̄⟩ = ⟨d-1̄ | (S̃_d^{(0,1)})² | d-1̄⟩`. -/
def QF3 {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) : Prop :=
  ⟪opS (0 : ZMod d) (1 : ZMod d) (C (logicalKet 0)),
    opS (0 : ZMod d) (1 : ZMod d) (C (logicalKet 0))⟫_ℂ =
  ⟪opS (0 : ZMod d) (1 : ZMod d) (C (logicalKet ((d - 1 : ℕ) : ZMod d))),
    opS (0 : ZMod d) (1 : ZMod d) (C (logicalKet ((d - 1 : ℕ) : ZMod d)))⟫_ℂ

theorem qf3_iff {d N : ℕ} [NeZero d] (C : QuditSpace d →ₗᵢ[ℂ] symSpace d N) :
    QF3 C ↔
      ⟪opS (0 : ZMod d) (1 : ZMod d) (C (logicalKet 0)),
        opS (0 : ZMod d) (1 : ZMod d) (C (logicalKet 0))⟫_ℂ =
      ⟪opS (0 : ZMod d) (1 : ZMod d) (C (logicalKet ((d - 1 : ℕ) : ZMod d))),
        opS (0 : ZMod d) (1 : ZMod d) (C (logicalKet ((d - 1 : ℕ) : ZMod d)))⟫_ℂ := by
  rfl

end Papers.arxiv_2410_02407
