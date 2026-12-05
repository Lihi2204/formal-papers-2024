module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09097.IsoOR
public import Papers.arxiv_2407_09097.CosetAIP
public import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Lifting Relaxations Across CFI and `OR^ISO` (Section 6.3, Lemmas 6.7–6.10)

This module formalizes:
- Width restriction of `IP`/`BLP`/`AIP` solutions (`isIPSolution_restrict`) and the implication
  `AIPSolves → BLPAIPSolves / BAkSolves / CLAPSolves / ZAffineSolves`
  (`algorithms_solve_of_aipSolves`).
- **Lemma 6.7 (`lem_cfi_p_solution`)** and **Lemma 6.8 (`lem_cfi_k_consistency`)**: lifting
  `p`-solutions and `k`-consistency from a `Γ`-coset-CSP `B` to `BI(CFI_A(Γ, B); CFI_B(Γ, B))`.
- **Lemma 6.9 (`lem_or_construction_p_solution`)** and **Lemma 6.10
  (`lem_or_construction_k_consistency`)**: lifting `p`-solutions and `k`-consistency across
  `OR^ISO`.
-/

public section

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset

/-! ### Width Restriction for `IP`/`BLP`/`AIP` Solutions and Subsumption by `AIP` -/

/-- Restricting an `IPVar L B A k₂` assignment to width `k₁ ≤ k₂`. -/
@[expose] def restrictIPVar {L : Language.{0, 0}} {B A : Type*} [L.Structure B] [L.Structure A]
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (Φ : IPVar L B A k₂ → ℚ) : IPVar L B A k₁ → ℚ
  | .lam X f => Φ (.lam ⟨X.1, X.2.trans h⟩ f)
  | .mu R b a => Φ (.mu R b a)

/-- Restricting a solution of `L^{k₂, A}_IP(B)` to any `k₁ ≤ k₂` preserves `IsIPSolution`
(assuming `L` has no `0`-ary relations when `k₁ = 0`). -/
theorem isIPSolution_restrict {L : Language.{0, 0}} [IsEmpty (L.Relations 0)] {B A : Type*}
    [L.Structure B] [L.Structure A] [Fintype A] {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (hk₂ : 1 ≤ k₂)
    {Φ : IPVar L B A k₂ → ℚ} (hΦ : IsIPSolution k₂ Φ) :
    IsIPSolution k₁ (restrictIPVar h Φ) := by
  classical
  rw [isIPSolution_iff] at hΦ ⊢
  refine ⟨fun X ↦ hΦ.1 ⟨X.1, X.2.trans h⟩, fun X Y hYX g ↦
    hΦ.2.1 ⟨X.1, X.2.trans h⟩ ⟨Y.1, Y.2.trans h⟩ hYX g, fun {r} R b idx f ↦ ?_⟩
  dsimp only
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ isEmptyElim (hr0 ▸ R)
  by_cases hk1 : k₁ = 0
  · subst hk1
    have hXemp : (tupleImage b.1 idx).1 = ∅ := by
      ext x; simp [mem_tupleImage_iff]
    let idx0 : Fin k₂ → Fin r := fun _ ↦ ⟨0, hr1⟩
    have hX0 : (tupleImage b.1 idx0).1 = {b.1 ⟨0, hr1⟩} := by
      ext x
      simp only [mem_tupleImage_iff, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun hx ↦ ⟨⟨0, hk₂⟩, hx.symm⟩⟩
    have hsum_part : ∑ a ∈ (relTupleFinset (L := L) (A := A) R).filter
          (fun a : {t : Fin r → A // RelMap R t} ↦
            ∀ j : Fin 0, a.1 (idx j) = f ⟨b.1 (idx j), mem_tupleImage_apply b.1 idx j⟩),
          Φ (.mu R b a) =
        ∑ a₀ : A, ∑ a ∈ (relTupleFinset (L := L) (A := A) R).filter
          (fun a : {t : Fin r → A // RelMap R t} ↦ a.1 ⟨0, hr1⟩ = a₀), Φ (.mu R b a) := by
      have hfilt : (relTupleFinset (L := L) (A := A) R).filter
          (fun a : {t : Fin r → A // RelMap R t} ↦
            ∀ j : Fin 0, a.1 (idx j) = f ⟨b.1 (idx j), mem_tupleImage_apply b.1 idx j⟩) =
          relTupleFinset (L := L) (A := A) R := by
        ext a; simp
      rw [hfilt]
      exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
    simp only [restrictIPVar]
    trans (∑ a₀ : A, ∑ a ∈ (relTupleFinset (L := L) (A := A) R).filter
        (fun a : {t : Fin r → A // RelMap R t} ↦ a.1 ⟨0, hr1⟩ = a₀), Φ (.mu R b a))
    · convert hsum_part using 1
      congr 1
      ext a
      simp
    have hterm : ∀ a₀ : A,
        ∑ a ∈ (relTupleFinset (L := L) (A := A) R).filter
          (fun a : {t : Fin r → A // RelMap R t} ↦ a.1 ⟨0, hr1⟩ = a₀), Φ (.mu R b a) =
        Φ (.lam (tupleImage b.1 idx0) (fun _ ↦ a₀)) := fun a₀ ↦ by
      have hB3 := hΦ.2.2 R b idx0 (fun _ ↦ a₀)
      dsimp only at hB3
      convert hB3 using 2
      ext a
      simp only [Finset.mem_filter, mem_relTupleFinset, true_and]
      exact ⟨fun h _ ↦ h, fun h ↦ h ⟨0, hk₂⟩⟩
    simp_rw [hterm]
    have hsum_lam : ∑ a₀ : A, Φ (.lam (tupleImage b.1 idx0) (fun _ ↦ a₀)) =
        ∑ g ∈ mapFinset (tupleImage b.1 idx0).1, Φ (.lam (tupleImage b.1 idx0) g) := by
      refine Finset.sum_bij (fun a₀ _ ↦ fun _ ↦ a₀) (fun _ _ ↦ mem_mapFinset _ _) ?_ ?_
        (fun _ _ ↦ rfl)
      · intro a₁ _ a₂ _ heq
        exact congrFun heq ⟨b.1 ⟨0, hr1⟩, mem_tupleImage_apply b.1 idx0 ⟨0, hk₂⟩⟩
      · intro g _
        refine ⟨g ⟨b.1 ⟨0, hr1⟩, mem_tupleImage_apply b.1 idx0 ⟨0, hk₂⟩⟩, Finset.mem_univ _,
          funext fun x ↦ ?_⟩
        have hx : x = ⟨b.1 ⟨0, hr1⟩, mem_tupleImage_apply b.1 idx0 ⟨0, hk₂⟩⟩ :=
          Subtype.ext (Finset.mem_singleton.mp (hX0 ▸ x.2))
        rw [hx]
    rw [hsum_lam, hΦ.1 (tupleImage b.1 idx0)]
    have hsum_emp := hΦ.1 ⟨(tupleImage b.1 idx).1, (tupleImage b.1 idx).2.trans h⟩
    have hcard_emp : mapFinset (A := A) (tupleImage b.1 idx).1 = {f} := by
      ext g
      simp only [mem_mapFinset, Finset.mem_singleton, true_iff]
      funext ⟨x, hx⟩
      exact False.elim (Finset.notMem_empty x (hXemp ▸ hx))
    rw [hcard_emp, Finset.sum_singleton] at hsum_emp
    exact hsum_emp.symm
  · have hk1_pos : 0 < k₁ := Nat.pos_of_ne_zero hk1
    let idx' : Fin k₂ → Fin r :=
      fun j ↦ if hj : j.1 < k₁ then idx ⟨j.1, hj⟩ else idx ⟨0, hk1_pos⟩
    have hXeq : (tupleImage b.1 idx').1 = (tupleImage b.1 idx).1 := by
      ext x
      simp only [mem_tupleImage_iff]
      constructor
      · rintro ⟨j, rfl⟩
        by_cases hj : j.1 < k₁
        · exact ⟨⟨j.1, hj⟩, by simp [idx', hj]⟩
        · exact ⟨⟨0, hk1_pos⟩, by simp [idx', hj]⟩
      · rintro ⟨j, rfl⟩
        exact ⟨⟨j.1, lt_of_lt_of_le j.2 h⟩, by simp [idx', j.2]⟩
    let f' : (tupleImage b.1 idx').1 → A := fun x ↦ f ⟨x.1, hXeq ▸ x.2⟩
    have hB3 := hΦ.2.2 R b idx' f'
    dsimp only at hB3
    have hsum_eq : (∑ a ∈ (relTupleFinset (L := L) (A := A) R).filter
          (fun a : {t : Fin r → A // RelMap R t} ↦
            ∀ j : Fin k₁, a.1 (idx j) = f ⟨b.1 (idx j), mem_tupleImage_apply b.1 idx j⟩),
          restrictIPVar h Φ (.mu R b a)) =
        ∑ a ∈ (relTupleFinset (L := L) (A := A) R).filter
          (fun a : {t : Fin r → A // RelMap R t} ↦
            ∀ j : Fin k₂, a.1 (idx' j) = f' ⟨b.1 (idx' j), mem_tupleImage_apply b.1 idx' j⟩),
          Φ (.mu R b a) := by
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext a
      simp only [Finset.mem_filter, mem_relTupleFinset, true_and]
      constructor
      · intro ha j
        by_cases hj : j.1 < k₁
        · have : idx' j = idx ⟨j.1, hj⟩ := by simp [idx', hj]
          simp only [f', this]; exact ha ⟨j.1, hj⟩
        · have : idx' j = idx ⟨0, hk1_pos⟩ := by simp [idx', hj]
          simp only [f', this]; exact ha ⟨0, hk1_pos⟩
      · intro ha j
        have h1 := ha ⟨j.1, lt_of_lt_of_le j.2 h⟩
        have : idx' ⟨j.1, lt_of_lt_of_le j.2 h⟩ = idx j := by simp [idx', j.2]
        simpa [f', this] using h1
    have hvarEqAux : ∀ (X₁ X₂ : Finset B) (h1 : X₁.card ≤ k₂) (h2 : X₂.card ≤ k₂) (hX : X₁ = X₂)
        (f₂ : X₂ → A),
        (IPVar.lam (L := L) ⟨X₁, h1⟩ (fun x ↦ f₂ ⟨x.1, hX ▸ x.2⟩) : IPVar L B A k₂) =
          IPVar.lam ⟨X₂, h2⟩ f₂ := by
      rintro X₁ _ h1 h2 rfl f₂; rfl
    have hvarEq : (IPVar.lam (L := L) (tupleImage b.1 idx') f' : IPVar L B A k₂) =
        IPVar.lam ⟨(tupleImage b.1 idx).1, (tupleImage b.1 idx).2.trans h⟩ f :=
      hvarEqAux (tupleImage b.1 idx').1 (tupleImage b.1 idx).1 (tupleImage b.1 idx').2
        ((tupleImage b.1 idx).2.trans h) hXeq f
    calc _ = ∑ a ∈ (relTupleFinset (L := L) (A := A) R).filter
            (fun a : {t : Fin r → A // RelMap R t} ↦
              ∀ j : Fin k₂, a.1 (idx' j) = f' ⟨b.1 (idx' j), mem_tupleImage_apply b.1 idx' j⟩),
            Φ (.mu R b a) := by convert hsum_eq
      _ = Φ (.lam (tupleImage b.1 idx') f') := by convert hB3
      _ = restrictIPVar h Φ (.lam (tupleImage b.1 idx) f) := by rw [hvarEq]; rfl

/-- `restrictIPVar` preserves `IsBLPSolution`. -/
theorem isBLPSolution_restrict {L : Language.{0, 0}} [IsEmpty (L.Relations 0)] {B A : Type*}
    [L.Structure B] [L.Structure A] [Fintype A] {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (hk₂ : 1 ≤ k₂)
    {Φ : IPVar L B A k₂ → ℚ} (hΦ : IsBLPSolution k₂ Φ) :
    IsBLPSolution k₁ (restrictIPVar h Φ) := by
  rw [isBLPSolution_iff] at hΦ ⊢
  exact ⟨isIPSolution_restrict h hk₂ hΦ.1, fun x ↦ by cases x <;> exact hΦ.2 _⟩

/-- `restrictIPVar` preserves `IsAIPSolution`. -/
theorem isAIPSolution_restrict {L : Language.{0, 0}} [IsEmpty (L.Relations 0)] {B A : Type*}
    [L.Structure B] [L.Structure A] [Fintype A] {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (hk₂ : 1 ≤ k₂)
    {Φ : IPVar L B A k₂ → ℚ} (hΦ : IsAIPSolution k₂ Φ) :
    IsAIPSolution k₁ (restrictIPVar h Φ) := by
  rw [isAIPSolution_iff] at hΦ ⊢
  exact ⟨isIPSolution_restrict h hk₂ hΦ.1, fun x ↦ by cases x <;> exact hΦ.2 _⟩

/-- If `AIP` solves `CSP(A)` (for a relational template `A` with no `0`-ary relations and max
arity `r_max`), then `BLP+AIP`, `BA^k` (for `k ≥ 1`), `CLAP`, and `ℤ`-affine `k`-consistency
(for `k ≥ max 1 r_max`) all solve `CSP(A)`. -/
theorem algorithms_solve_of_aipSolves {L : Language.{0, 0}} [L.IsRelational]
    [IsEmpty (L.Relations 0)] [Finite (Σ r, L.Relations r)]
    (A : Type) [L.Structure A] [Fintype A] (r_max : ℕ)
    (har : ∀ {r : ℕ}, Nonempty (L.Relations r) → r ≤ r_max)
    (hAIP : AIPSolves L A) :
    BLPAIPSolves L A ∧
    (∀ k : ℕ → ℕ, (∀ n, 1 ≤ k n) → BAkSolves L A k) ∧
    CLAPSolves L A ∧
    (∀ k : ℕ → ℕ, (∀ n, max 1 r_max ≤ k n) → ZAffineSolves L A k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [blpAIPSolves_iff]
    intro B _ _
    refine ⟨fun hacc ↦ (aipSolves_iff.mp hAIP B).mp ?_, bakAccepts_of_inCSP 1⟩
    change BAkAccepts L A B 1 at hacc
    rw [bakAccepts_iff, bakAcceptsWith_iff] at hacc
    rw [aipAccepts_iff]
    obtain ⟨_, _, Ξ, hΞ, _, _⟩ := hacc
    exact ⟨Ξ, hΞ⟩
  · intro k hk
    rw [bakSolves_iff]
    intro B _ _
    refine ⟨fun hacc ↦ (aipSolves_iff.mp hAIP B).mp ?_, bakAccepts_of_inCSP _⟩
    rw [bakAccepts_iff, bakAcceptsWith_iff] at hacc
    rw [aipAccepts_iff]
    obtain ⟨_, _, Ξ, hΞ, _, _⟩ := hacc
    exact ⟨restrictIPVar (hk (Fintype.card B)) Ξ,
      isAIPSolution_restrict (hk (Fintype.card B)) (hk (Fintype.card B)) hΞ⟩
  · rw [lem_clap_iff_weak, clapPrimeSolves_iff]
    intro B _ _
    refine ⟨fun hacc ↦ (aipSolves_iff.mp hAIP B).mp ?_, clapPrimeAccepts_of_inCSP⟩
    rw [clapPrimeAccepts_iff, bakAcceptsWith_iff] at hacc
    rw [aipAccepts_iff]
    obtain ⟨_, _, _, Ξ, hΞ, _, _⟩ := hacc
    exact ⟨Ξ, hΞ⟩
  · intro k hk
    rw [zAffineSolves_iff]
    intro B _ _
    refine ⟨fun hacc ↦ (aipSolves_iff.mp hAIP B).mp ?_, zAffineAccepts_of_inCSP _⟩
    obtain ⟨z, hz⟩ := zAffineAccepts_iff.mp hacc
    rw [isZAffineSolution_iff] at hz
    let kn := k (Fintype.card B)
    have hkn1 : 1 ≤ kn := (le_max_left 1 r_max).trans (hk (Fintype.card B))
    have hknr : ∀ {r : ℕ}, Nonempty (L.Relations r) → r ≤ kn := fun hr ↦
      (har hr).trans ((le_max_right 1 r_max).trans (hk (Fintype.card B)))
    have hw : IsWidthKSolution kn (fun v : CSPVar L B A kn ↦ (z v : ℚ)) := by
      rw [isWidthKSolution_iff]
      refine ⟨?_, ?_⟩
      · intro X hX x hx
        dsimp only
        intro g
        classical
        have hsub : X.erase x ⊆ X := Finset.erase_subset x X
        have hXe : (X.erase x).card ≤ kn := (Finset.card_le_card hsub).trans hX
        by_cases hg : g ∈ kConsistency L B A kn ⟨X.erase x, hXe⟩
        · have heq := hz.2.2 ⟨X, hX⟩ ⟨X.erase x, hXe⟩ hsub g hg
          exact_mod_cast heq
        · have hg0 : z ⟨⟨X.erase x, hXe⟩, g⟩ = 0 := hz.1 ⟨X.erase x, hXe⟩ g hg
          rw [hg0, Int.cast_zero]
          refine Finset.sum_eq_zero fun f hf ↦ ?_
          simp only [Finset.mem_filter, mem_partialHomFinset, true_and] at hf
          have hfnot : f ∉ kConsistency L B A kn ⟨X, hX⟩ := fun hfmem ↦
            hg (hf ▸ (isKConsistent_iff.mp (isKConsistent_kConsistency L B A kn)).2
              ⟨X, hX⟩ ⟨X.erase x, hXe⟩ hsub f hfmem)
          rw [hz.1 ⟨X, hX⟩ f hfnot, Int.cast_zero]
      · have h1 := hz.2.1 ⟨∅, Nat.zero_le _⟩
        exact_mod_cast h1
    have haip_kn := (lem_cspiso_implies_aip hknr hw).2.2 (fun v ↦ ⟨z v, rfl⟩)
    rw [aipAccepts_iff]
    exact ⟨restrictIPVar hkn1 (ipOfWidthK hknr (fun v ↦ (z v : ℚ))),
      isAIPSolution_restrict hkn1 hkn1 haip_kn⟩

/-! ### Generic Lifting of `p`-Solutions and `k`-Consistency Along Compatible Maps -/

/-- Generic helper: lifts a `p`-solution `Φ` of `L^{k₁, A₁}_CSP(B₁)` to a `p`-solution `Ψ` of
`L^{k₂, A₂}_CSP(B₂)` along any monotone projection `proj : Finset B₂ → Finset B₁` and injective,
restriction-compatible lifting `lift : ∀ Y, PartialHom L₁ (proj Y) → PartialHom L₂ Y`. -/
private theorem lift_p_solution_of_map {L₁ L₂ : Language.{0, 0}} [IsEmpty (L₁.Relations 0)]
    [IsEmpty (L₂.Relations 0)] {B₁ A₁ B₂ A₂ : Type*}
    [L₁.Structure B₁] [L₁.Structure A₁] [Fintype A₁]
    [L₂.Structure B₂] [L₂.Structure A₂] [Fintype A₂]
    {k₁ k₂ p : ℕ} (proj : Finset B₂ → Finset B₁)
    (hcard : ∀ Y : Finset B₂, Y.card ≤ k₂ → (proj Y).card ≤ k₁)
    (hmono : ∀ {Y₁ Y₂ : Finset B₂}, Y₁ ⊆ Y₂ → proj Y₁ ⊆ proj Y₂)
    (hproj_emp : proj ∅ = ∅)
    (lift : ∀ Y : Finset B₂, PartialHom L₁ (B := B₁) (A := A₁) (proj Y) →
      PartialHom L₂ (B := B₂) (A := A₂) Y)
    (hinj : ∀ Y : Finset B₂, Function.Injective (lift Y))
    (hres : ∀ {Y' Y : Finset B₂} (hY : Y' ⊆ Y)
      (f : PartialHom L₁ (B := B₁) (A := A₁) (proj Y)),
      (lift Y f).restrict hY = lift Y' (f.restrict (hmono hY)))
    {Φ : CSPVar L₁ B₁ A₁ k₁ → ℚ}
    (hΦ : IsPSolution p (widthKSystem L₁ B₁ A₁ k₁) Φ) :
    let Ψ : CSPVar L₂ B₂ A₂ k₂ → ℚ := fun ⟨Y, g⟩ ↦ by
      classical
      exact if h : ∃ f : PartialHom L₁ (B := B₁) (A := A₁) (proj Y.1), lift Y.1 f = g then
        Φ ⟨⟨proj Y.1, hcard Y.1 Y.2⟩, h.choose⟩
      else 0
    IsPSolution p (widthKSystem L₂ B₂ A₂ k₂) Ψ ∧
    (∀ (Y : {Z : Finset B₂ // Z.card ≤ k₂}) (f : PartialHom L₁ (B := B₁) (A := A₁) (proj Y.1)),
      Ψ ⟨Y, lift Y.1 f⟩ = Φ ⟨⟨proj Y.1, hcard Y.1 Y.2⟩, f⟩) ∧
    (∀ (Y : {Z : Finset B₂ // Z.card ≤ k₂}) (g : PartialHom L₂ (B := B₂) (A := A₂) Y.1),
      (¬ ∃ f : PartialHom L₁ (B := B₁) (A := A₁) (proj Y.1), lift Y.1 f = g) → Ψ ⟨Y, g⟩ = 0) := by
  classical
  dsimp only
  rw [isPSolution_iff] at hΦ
  let Ψ : CSPVar L₂ B₂ A₂ k₂ → ℚ := fun ⟨Y, g⟩ ↦
    if h : ∃ f : PartialHom L₁ (B := B₁) (A := A₁) (proj Y.1), lift Y.1 f = g then
      Φ ⟨⟨proj Y.1, hcard Y.1 Y.2⟩, h.choose⟩
    else 0
  have hΨ_lift : ∀ (Y : {Z : Finset B₂ // Z.card ≤ k₂})
      (f : PartialHom L₁ (B := B₁) (A := A₁) (proj Y.1)),
      Ψ ⟨Y, lift Y.1 f⟩ = Φ ⟨⟨proj Y.1, hcard Y.1 Y.2⟩, f⟩ := fun Y f ↦ by
    have hex : ∃ f', lift Y.1 f' = lift Y.1 f := ⟨f, rfl⟩
    simp only [Ψ, dite_eq_left_of_eq_true (eq_true hex)]
    rw [hinj Y.1 hex.choose_spec]
  have hΨ_zero : ∀ (Y : {Z : Finset B₂ // Z.card ≤ k₂})
      (g : PartialHom L₂ (B := B₂) (A := A₂) Y.1),
      (¬ ∃ f, lift Y.1 f = g) → Ψ ⟨Y, g⟩ = 0 := fun Y g hnot ↦ by
    simp [Ψ, hnot]
  refine ⟨isPSolution_iff.mpr ⟨?_, ?_⟩, hΨ_lift, hΨ_zero⟩
  · rw [isSolution_widthKSystem_iff, isWidthKSolution_iff]
    have hΦw : IsWidthKSolution k₁ Φ := (isSolution_widthKSystem_iff k₁ Φ).mp hΦ.1
    refine ⟨?_, ?_⟩
    · intro Y hY c hc
      dsimp only
      intro g'
      let Y' : {Z : Finset B₂ // Z.card ≤ k₂} :=
        ⟨Y.erase c, (Finset.card_le_card (Finset.erase_subset c Y)).trans hY⟩
      by_cases hg' :
          ∃ g : PartialHom L₁ (B := B₁) (A := A₁) (proj (Y.erase c)), lift (Y.erase c) g = g'
      · obtain ⟨g, rfl⟩ := hg'
        change (∑ f ∈ (partialHomFinset Y).filter
            (fun f ↦ f.restrict (Finset.erase_subset c Y) = lift (Y.erase c) g),
            Ψ ⟨⟨Y, hY⟩, f⟩) = Ψ ⟨Y', lift (Y.erase c) g⟩
        rw [hΨ_lift Y' g,
          ← lem_csp_iso_subsets hΦw (hcard Y hY) (hmono (Finset.erase_subset c Y)) g]
        symm
        refine Finset.sum_of_injOn (lift Y) (fun _ _ _ _ h ↦ hinj Y h) ?_ ?_ ?_
        · intro f hf
          simp only [Finset.mem_coe, Finset.mem_filter, mem_partialHomFinset, true_and] at hf ⊢
          rw [hres (Finset.erase_subset c Y) f, hf]
        · intro f' hf' hnot
          simp only [Finset.mem_filter, mem_partialHomFinset, true_and] at hf'
          apply hΨ_zero ⟨Y, hY⟩ f'
          rintro ⟨f, rfl⟩
          apply hnot
          refine ⟨f, ?_, rfl⟩
          simp only [Finset.mem_coe, Finset.mem_filter, mem_partialHomFinset, true_and]
          rw [hres (Finset.erase_subset c Y) f] at hf'
          exact hinj (Y.erase c) hf'
        · intro f _
          exact (hΨ_lift ⟨Y, hY⟩ f).symm
      · change (∑ f ∈ (partialHomFinset Y).filter
            (fun f ↦ f.restrict (Finset.erase_subset c Y) = g'),
            Ψ ⟨⟨Y, hY⟩, f⟩) = Ψ ⟨Y', g'⟩
        rw [hΨ_zero Y' g' hg']
        refine Finset.sum_eq_zero fun f' hf' ↦ ?_
        simp only [Finset.mem_filter, mem_partialHomFinset, true_and] at hf'
        apply hΨ_zero ⟨Y, hY⟩ f'
        rintro ⟨f, rfl⟩
        exact hg' ⟨f.restrict (hmono (Finset.erase_subset c Y)),
          (hres (Finset.erase_subset c Y) f).symm.trans hf'⟩
    · have huniq₂ : partialHomFinset (L := L₂) (B := B₂) (A := A₂) ∅ = {PartialHom.empty} := by
        ext p
        simp only [mem_partialHomFinset, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim p PartialHom.empty
      have huniq₁ : partialHomFinset (L := L₁) (B := B₁) (A := A₁) ∅ = {PartialHom.empty} := by
        ext p
        simp only [mem_partialHomFinset, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim p PartialHom.empty
      rw [huniq₂, Finset.sum_singleton]
      let f₀ : PartialHom L₁ (B := B₁) (A := A₁) (proj ∅) := hproj_emp ▸ PartialHom.empty
      have hlift0 : lift ∅ f₀ = PartialHom.empty := Subsingleton.elim _ _
      have hval := hΨ_lift ⟨∅, Nat.zero_le _⟩ f₀
      rw [hlift0] at hval
      change Ψ ⟨⟨∅, Nat.zero_le _⟩, PartialHom.empty⟩ = 1
      rw [hval]
      have hvarEqAux : ∀ (E : Finset B₁) (hE : E = ∅) (hEc : E.card ≤ k₁)
          (f : PartialHom L₁ (B := B₁) (A := A₁) E),
          (⟨⟨E, hEc⟩, f⟩ : CSPVar L₁ B₁ A₁ k₁) = ⟨⟨∅, Nat.zero_le _⟩, PartialHom.empty⟩ := by
        rintro _ rfl _ f
        exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
      rw [hvarEqAux (proj ∅) hproj_emp _ f₀]
      have h1 := (isWidthKSolution_iff.mp hΦw).2
      rwa [huniq₁, Finset.sum_singleton] at h1
  · intro ⟨Y, g⟩
    by_cases h : ∃ f : PartialHom L₁ (B := B₁) (A := A₁) (proj Y.1), lift Y.1 f = g
    · simp only [dite_eq_left_of_eq_true (eq_true h)]
      exact hΦ.2 _
    · simp only [dite_eq_right_of_eq_false (eq_false h)]
      exact Or.inl trivial

/-- Generic helper: lifts `k`-consistency survival along a monotone projection `proj` and
restriction-compatible lifting `lift`. -/
private theorem lift_k_consistency_of_map {L₁ L₂ : Language.{0, 0}} {B₁ A₁ B₂ A₂ : Type*}
    [L₁.Structure B₁] [L₁.Structure A₁]
    [L₂.Structure B₂] [L₂.Structure A₂]
    {k₁ k₂ : ℕ} (proj : Finset B₂ → Finset B₁)
    (hcard : ∀ Y : Finset B₂, Y.card ≤ k₂ → (proj Y).card ≤ k₁)
    (hmono : ∀ {Y₁ Y₂ : Finset B₂}, Y₁ ⊆ Y₂ → proj Y₁ ⊆ proj Y₂)
    (lift : ∀ Y : Finset B₂, PartialHom L₁ (B := B₁) (A := A₁) (proj Y) →
      PartialHom L₂ (B := B₂) (A := A₂) Y)
    (hres : ∀ {Y' Y : Finset B₂} (hY : Y' ⊆ Y)
      (f : PartialHom L₁ (B := B₁) (A := A₁) (proj Y)),
      (lift Y f).restrict hY = lift Y' (f.restrict (hmono hY)))
    (Y : {Z : Finset B₂ // Z.card ≤ k₂})
    (f : PartialHom L₁ (B := B₁) (A := A₁) (proj Y.1))
    (hf : f ∈ kConsistency L₁ B₁ A₁ k₁ ⟨proj Y.1, hcard Y.1 Y.2⟩) :
    lift Y.1 f ∈ kConsistency L₂ B₂ A₂ k₂ Y := by
  let κ : KConsistencyFamily L₂ B₂ A₂ k₂ := fun X ↦
    {g | ∃ f' ∈ kConsistency L₁ B₁ A₁ k₁ ⟨proj X.1, hcard X.1 X.2⟩, lift X.1 f' = g}
  have hκ : IsKConsistent κ := by
    obtain ⟨hforth₁, hdown₁⟩ := isKConsistent_iff.mp (isKConsistent_kConsistency L₁ B₁ A₁ k₁)
    refine isKConsistent_iff.mpr ⟨?_, ?_⟩
    · rintro X Y' hYX g ⟨f', hf', rfl⟩
      obtain ⟨fX, hfX, hresf⟩ := hforth₁ ⟨proj X.1, hcard X.1 X.2⟩ ⟨proj Y'.1, hcard Y'.1 Y'.2⟩
        (hmono hYX) f' hf'
      exact ⟨lift X.1 fX, ⟨fX, hfX, rfl⟩, (hres hYX fX).trans (congrArg (lift Y'.1) hresf)⟩
    · rintro X Y' hYX g ⟨f', hf', rfl⟩
      exact ⟨f'.restrict (hmono hYX),
        hdown₁ ⟨proj X.1, hcard X.1 X.2⟩ ⟨proj Y'.1, hcard Y'.1 Y'.2⟩ (hmono hYX) f' hf',
        (hres hYX f').symm⟩
  exact le_kConsistency_of_isKConsistent hκ Y ⟨f, hf, rfl⟩

/-! ### CFI Lifting: Lemmas 6.7 and 6.8 -/

/-- The variable support `Ŷ ⊆ B` of a finite set of CFI colors `Y ⊆ CFIColor Γ r B`
(Section 6.3). -/
noncomputable def cfiVarSupport {Γ : Type} [Group Γ] {r : ℕ} {B : Type}
    [(CosetLang Γ r).Structure B] (Y : Finset (CFIColor Γ r B)) : Finset B :=
  let _ : DecidableEq B := Classical.decEq B
  Y.biUnion fun
    | .inl x => {x}
    | .inr C => Finset.univ.image C.2.2.1

/-- Monotonicity of `cfiVarSupport`. -/
theorem cfiVarSupport_mono {Γ : Type} [Group Γ] {r : ℕ} {B : Type}
    [(CosetLang Γ r).Structure B] {Y₁ Y₂ : Finset (CFIColor Γ r B)} (h : Y₁ ⊆ Y₂) :
    cfiVarSupport Y₁ ⊆ cfiVarSupport Y₂ := by
  classical
  exact Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- `cfiVarSupport ∅ = ∅`. -/
theorem cfiVarSupport_empty {Γ : Type} [Group Γ] {r : ℕ} {B : Type}
    [(CosetLang Γ r).Structure B] : cfiVarSupport (Γ := Γ) (r := r) (B := B) ∅ = ∅ := by
  classical
  simp [cfiVarSupport]

/-- Cardinality bound `|Ŷ| ≤ r * |Y|` (for `1 ≤ r`). -/
theorem card_cfiVarSupport_le {Γ : Type} [Group Γ] {r : ℕ} (hr : 1 ≤ r) {B : Type}
    [(CosetLang Γ r).Structure B] (Y : Finset (CFIColor Γ r B)) :
    (cfiVarSupport Y).card ≤ r * Y.card := by
  classical
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ c ∈ Y,
        (match c with | .inl x => ({x} : Finset B) | .inr C => Finset.univ.image C.2.2.1).card
      ≤ ∑ _c ∈ Y, r := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        cases c with
        | inl x => simpa using hr
        | inr C => exact Finset.card_image_le.trans (by simpa using C.2.1.2.2.1)
    _ = r * Y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private theorem mem_cfiVarSupport_inl {Γ : Type} [Group Γ] {r : ℕ} {B : Type}
    [(CosetLang Γ r).Structure B] {Y : Finset (CFIColor Γ r B)} {x : B} (hx : .inl x ∈ Y) :
    x ∈ cfiVarSupport Y := by
  classical
  exact Finset.mem_biUnion.mpr ⟨.inl x, hx, Finset.mem_singleton_self x⟩

private theorem mem_cfiVarSupport_inr {Γ : Type} [Group Γ] {r : ℕ} {B : Type}
    [(CosetLang Γ r).Structure B] {Y : Finset (CFIColor Γ r B)} {C : CosetConstraint Γ r B}
    (hC : .inr C ∈ Y) (j : Fin C.1) : C.2.2.1 j ∈ cfiVarSupport Y := by
  classical
  exact Finset.mem_biUnion.mpr ⟨.inr C, hC, Finset.mem_image_of_mem C.2.2.1 (Finset.mem_univ j)⟩

/-- Partial color-preserving isomorphism `CFI_A(Γ, B)[Y] ≃ CFI_B(Γ, B)[Y]` induced by a partial
homomorphism `f : B[Ŷ] → Γ^[r]` (Section 6.3). -/
noncomputable def cfiPartialIsoOfHom {Γ : Type} [Group Γ] {r : ℕ} {B : Type}
    [(CosetLang Γ r).Structure B] (Y : Finset (CFIColor Γ r B))
    (f : let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
      PartialHom (CosetLang Γ r) (B := B) (A := Γ) (cfiVarSupport Y)) :
    ColorIso ((cfiStructA Γ r B).induce (Y : Set (CFIColor Γ r B)))
      ((cfiStructB Γ r B).induce (Y : Set (CFIColor Γ r B))) :=
  let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
  have hshift_mem : ∀ (C : CosetConstraint Γ r B) (hC : .inr C ∈ Y) (g : Fin C.1 → Γ),
      g ∈ C.2.1.1 →
      (fun j ↦ g j * (f ⟨C.2.2.1 j, mem_cfiVarSupport_inr hC j⟩)⁻¹) ∈ cfiCosetSubgroup C.2.1 := by
    intro C hC g hg
    have hfC : (fun j ↦ f ⟨C.2.2.1 j, mem_cfiVarSupport_inr hC j⟩) ∈ C.2.1.1 :=
      f.map_rel' C.2.1 (fun j ↦ ⟨C.2.2.1 j, mem_cfiVarSupport_inr hC j⟩) C.2.2.2
    rw [cfiCoset_eq C.2.1] at hg hfC
    obtain ⟨d₁, hd₁, h1⟩ := hg
    obtain ⟨d₂, hd₂, h2⟩ := hfC
    have heq : (fun j ↦ g j * (f ⟨C.2.2.1 j, mem_cfiVarSupport_inr hC j⟩)⁻¹) = d₁ * d₂⁻¹ := by
      funext j
      have h1j : g j = d₁ j * cfiCosetRep C.2.1 j := (congrFun h1 j).symm
      have h2j : f ⟨C.2.2.1 j, mem_cfiVarSupport_inr hC j⟩ = d₂ j * cfiCosetRep C.2.1 j :=
        (congrFun h2 j).symm
      simp [h1j, h2j, mul_assoc]
    rw [heq]
    exact (cfiCosetSubgroup C.2.1).mul_mem hd₁ ((cfiCosetSubgroup C.2.1).inv_mem hd₂)
  have hunshift_mem : ∀ (C : CosetConstraint Γ r B) (hC : .inr C ∈ Y) (h : Fin C.1 → Γ),
      h ∈ cfiCosetSubgroup C.2.1 →
      (fun j ↦ h j * f ⟨C.2.2.1 j, mem_cfiVarSupport_inr hC j⟩) ∈ C.2.1.1 := by
    intro C hC h hh
    have hfC : (fun j ↦ f ⟨C.2.2.1 j, mem_cfiVarSupport_inr hC j⟩) ∈ C.2.1.1 :=
      f.map_rel' C.2.1 (fun j ↦ ⟨C.2.2.1 j, mem_cfiVarSupport_inr hC j⟩) C.2.2.2
    rw [cfiCoset_eq C.2.1] at hfC ⊢
    obtain ⟨d₂, hd₂, h2⟩ := hfC
    refine ⟨h * d₂, (cfiCosetSubgroup C.2.1).mul_mem hh hd₂, funext fun j ↦ ?_⟩
    have hj : f ⟨C.2.2.1 j, mem_cfiVarSupport_inr hC j⟩ = d₂ j * cfiCosetRep C.2.1 j :=
      (congrFun h2 j).symm
    simp [hj, mul_assoc]
  let toFun : ((cfiStructA Γ r B).induce (Y : Set _)).carrier →
      ((cfiStructB Γ r B).induce (Y : Set _)).carrier := fun v ↦ match v with
    | ⟨.inl (x, γ), hx⟩ => ⟨.inl (x, γ * (f ⟨x, mem_cfiVarSupport_inl hx⟩)⁻¹), hx⟩
    | ⟨.inr ⟨C, g, hg⟩, hC⟩ =>
      ⟨.inr ⟨C, fun j ↦ g j * (f ⟨C.2.2.1 j, mem_cfiVarSupport_inr hC j⟩)⁻¹,
        hshift_mem C hC g hg⟩, hC⟩
  { toEquiv :=
      { toFun := toFun
        invFun := fun v ↦ match v with
          | ⟨.inl (x, γ), hx⟩ => ⟨.inl (x, γ * f ⟨x, mem_cfiVarSupport_inl hx⟩), hx⟩
          | ⟨.inr ⟨C, h, hh⟩, hC⟩ =>
            ⟨.inr ⟨C, fun j ↦ h j * f ⟨C.2.2.1 j, mem_cfiVarSupport_inr hC j⟩,
              hunshift_mem C hC h hh⟩, hC⟩
        left_inv := fun v ↦ by
          rcases v with ⟨⟨x, γ⟩ | ⟨C, g, hg⟩, hv⟩
          · exact Subtype.ext (congrArg Sum.inl (Prod.ext rfl (inv_mul_cancel_right γ _)))
          · exact Subtype.ext (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext
              (funext fun j ↦ inv_mul_cancel_right (g j) _)))))
        right_inv := fun v ↦ by
          rcases v with ⟨⟨x, γ⟩ | ⟨C, h, hh⟩, hv⟩
          · exact Subtype.ext (congrArg Sum.inl (Prod.ext rfl (mul_inv_cancel_right γ _)))
          · exact Subtype.ext (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext
              (funext fun j ↦ mul_inv_cancel_right (h j) _))))) }
    map_color := fun v ↦ by rcases v with ⟨⟨x, γ⟩ | ⟨C, g, hg⟩, _⟩ <;> rfl
    map_rel := fun {n} R xs ↦ by
      match n, R with
      | 2, i =>
        have hxs : xs = ![xs 0, xs 1] := funext fun k ↦ by fin_cases k <;> rfl
        rw [hxs]
        rcases h0 : xs 0 with ⟨⟨x, γ⟩ | ⟨C, g, hg⟩, h0m⟩ <;>
          rcases h1 : xs 1 with ⟨⟨x', γ'⟩ | ⟨C', g', hg'⟩, h1m⟩
        · exact Iff.rfl
        · change (∃ hi : i.1 < C'.1, C'.2.2.1 ⟨i.1, hi⟩ = x ∧
              g' ⟨i.1, hi⟩ * (f ⟨C'.2.2.1 ⟨i.1, hi⟩,
                mem_cfiVarSupport_inr (Finset.mem_coe.mp h1m) ⟨i.1, hi⟩⟩)⁻¹ =
              γ * (f ⟨x, mem_cfiVarSupport_inl (Finset.mem_coe.mp h0m)⟩)⁻¹) ↔
            (∃ hi : i.1 < C'.1, C'.2.2.1 ⟨i.1, hi⟩ = x ∧ g' ⟨i.1, hi⟩ = γ)
          refine exists_congr fun hi ↦ and_congr_right fun hx ↦ ?_
          have hsub : (⟨C'.2.2.1 ⟨i.1, hi⟩,
              mem_cfiVarSupport_inr (Finset.mem_coe.mp h1m) ⟨i.1, hi⟩⟩ :
              cfiVarSupport Y) = ⟨x, mem_cfiVarSupport_inl (Finset.mem_coe.mp h0m)⟩ :=
            Subtype.ext hx
          rw [hsub]
          exact ⟨fun heq ↦ mul_right_cancel heq, fun heq ↦ by rw [heq]⟩
        · change (∃ hi : i.1 < C.1, C.2.2.1 ⟨i.1, hi⟩ = x' ∧
              g ⟨i.1, hi⟩ * (f ⟨C.2.2.1 ⟨i.1, hi⟩,
                mem_cfiVarSupport_inr (Finset.mem_coe.mp h0m) ⟨i.1, hi⟩⟩)⁻¹ =
              γ' * (f ⟨x', mem_cfiVarSupport_inl (Finset.mem_coe.mp h1m)⟩)⁻¹) ↔
            (∃ hi : i.1 < C.1, C.2.2.1 ⟨i.1, hi⟩ = x' ∧ g ⟨i.1, hi⟩ = γ')
          refine exists_congr fun hi ↦ and_congr_right fun hx ↦ ?_
          have hsub : (⟨C.2.2.1 ⟨i.1, hi⟩,
              mem_cfiVarSupport_inr (Finset.mem_coe.mp h0m) ⟨i.1, hi⟩⟩ :
              cfiVarSupport Y) = ⟨x', mem_cfiVarSupport_inl (Finset.mem_coe.mp h1m)⟩ :=
            Subtype.ext hx
          rw [hsub]
          exact ⟨fun heq ↦ mul_right_cancel heq, fun heq ↦ by rw [heq]⟩
        · exact Iff.rfl }

private theorem cfiPartialIsoOfHom_injective {Γ : Type} [Group Γ] {r : ℕ} {B : Type}
    [(CosetLang Γ r).Structure B] (Y : Finset (CFIColor Γ r B)) :
    let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
    Function.Injective (cfiPartialIsoOfHom (Γ := Γ) (r := r) (B := B) Y) := by
  classical
  dsimp only
  let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
  intro f₁ f₂ heq
  apply DFunLike.ext
  intro ⟨x, hx⟩
  obtain ⟨c, hcY, hxc⟩ := Finset.mem_biUnion.mp hx
  cases c with
  | inl x' =>
    have hxx' : x = x' := Finset.mem_singleton.mp hxc
    subst hxx'
    have hv := congrArg (fun φ : ColorIso ((cfiStructA Γ r B).induce (Y : Set _))
        ((cfiStructB Γ r B).induce (Y : Set _)) ↦ (φ.toEquiv ⟨.inl (x, 1), hcY⟩).1) heq
    have hinv : (f₁ ⟨x, hx⟩)⁻¹ = (f₂ ⟨x, hx⟩)⁻¹ := by
      have hv' := (Prod.mk.inj (Sum.inl.inj hv)).2
      simpa using hv'
    exact inv_injective hinv
  | inr C =>
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxc
    have hδ : cfiCosetRep C.2.1 ∈ C.2.1.1 := by
      rw [cfiCoset_eq C.2.1]
      exact ⟨1, (cfiCosetSubgroup C.2.1).one_mem, one_mul _⟩
    have hv := congrArg (fun φ : ColorIso ((cfiStructA Γ r B).induce (Y : Set _))
        ((cfiStructB Γ r B).induce (Y : Set _)) ↦
        (φ.toEquiv ⟨.inr ⟨C, cfiCosetRep C.2.1, hδ⟩, hcY⟩).1) heq
    dsimp only [cfiPartialIsoOfHom] at hv
    have hv' := Sum.inr.inj hv
    have hfun : (fun k ↦ cfiCosetRep C.2.1 k * (f₁ ⟨C.2.2.1 k, mem_cfiVarSupport_inr hcY k⟩)⁻¹) =
        (fun k ↦ cfiCosetRep C.2.1 k * (f₂ ⟨C.2.2.1 k, mem_cfiVarSupport_inr hcY k⟩)⁻¹) :=
      congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp hv').2)
    exact inv_injective (mul_left_cancel (congrFun hfun j))

private theorem cfiPartialIsoOfHom_restrict {Γ : Type} [Group Γ] {r : ℕ} {B : Type}
    [(CosetLang Γ r).Structure B] {Y' Y : Finset (CFIColor Γ r B)} (hY : Y' ⊆ Y)
    (f : let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
      PartialHom (CosetLang Γ r) (B := B) (A := Γ) (cfiVarSupport Y)) :
    let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
    (cfiPartialIsoOfHom Y f).restrict (Finset.coe_subset.mpr hY) =
      cfiPartialIsoOfHom Y' (f.restrict (cfiVarSupport_mono hY)) := by
  let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
  apply ColorIso.ext
  ext v
  rcases v with ⟨⟨x, γ⟩ | ⟨C, g, hg⟩, hv⟩ <;> rfl

/-- The partial homomorphism `f̂ : BI(CFI_A; CFI_B)[Y] → Sym_d^[2]` corresponding to a partial
homomorphism `f : B[Ŷ] → Γ^[r]` (Section 6.3). -/
noncomputable def cfiLiftPartialHom {Γ : Type} [Group Γ] [Finite Γ] {r : ℕ} {B : Type} [Finite B]
    [(CosetLang Γ r).Structure B] (d : ℕ) (hd2 : 2 ≤ d)
    (hdA : HasColorClassSizeLe (cfiStructA Γ r B) d) (Y : Finset (CFIColor Γ r B))
    (f : let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
      PartialHom (CosetLang Γ r) (B := B) (A := Γ) (cfiVarSupport Y)) :
    let _ : (CosetLang (Equiv.Perm (Fin d)) 2).Structure (CFIColor Γ r B) :=
      isoCosetSystem (cfiStructA Γ r B) (cfiStructB Γ r B) d 2 hd2 (by omega) hdA
    let _ : (CosetLang (Equiv.Perm (Fin d)) 2).Structure (Equiv.Perm (Fin d)) :=
      cosetTemplate (Equiv.Perm (Fin d)) 2
    PartialHom (CosetLang (Equiv.Perm (Fin d)) 2) (B := CFIColor Γ r B) (A := Equiv.Perm (Fin d))
      Y :=
  (isoCosetPartialHomEquiv (cfiStructA Γ r B) (cfiStructB Γ r B) d 2 hd2 (by omega)
    (fun n hn ↦ by match n, hn with | 0, _ | 1, _ | 2, _ => omega | n + 3, _ => exact inferInstance)
    hdA (cfiStruct_sameColorSizes Γ r B) Y).symm (cfiPartialIsoOfHom Y f)

private theorem cfiLiftPartialHom_injective {Γ : Type} [Group Γ] [Finite Γ] {r : ℕ} {B : Type}
    [Finite B] [(CosetLang Γ r).Structure B] (d : ℕ) (hd2 : 2 ≤ d)
    (hdA : HasColorClassSizeLe (cfiStructA Γ r B) d) (Y : Finset (CFIColor Γ r B)) :
    Function.Injective (cfiLiftPartialHom (Γ := Γ) (r := r) (B := B) d hd2 hdA Y) := by
  intro f₁ f₂ h
  exact cfiPartialIsoOfHom_injective Y ((Equiv.injective _) h)

private theorem cfiLiftPartialHom_restrict {Γ : Type} [Group Γ] [Finite Γ] {r : ℕ} {B : Type}
    [Finite B] [(CosetLang Γ r).Structure B] (d : ℕ) (hd2 : 2 ≤ d)
    (hdA : HasColorClassSizeLe (cfiStructA Γ r B) d) {Y' Y : Finset (CFIColor Γ r B)}
    (hY : Y' ⊆ Y)
    (f : let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
      PartialHom (CosetLang Γ r) (B := B) (A := Γ) (cfiVarSupport Y)) :
    let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
    let _ : (CosetLang (Equiv.Perm (Fin d)) 2).Structure (CFIColor Γ r B) :=
      isoCosetSystem (cfiStructA Γ r B) (cfiStructB Γ r B) d 2 hd2 (by omega) hdA
    let _ : (CosetLang (Equiv.Perm (Fin d)) 2).Structure (Equiv.Perm (Fin d)) :=
      cosetTemplate (Equiv.Perm (Fin d)) 2
    (cfiLiftPartialHom d hd2 hdA Y f).restrict hY =
      cfiLiftPartialHom d hd2 hdA Y' (f.restrict (cfiVarSupport_mono hY)) := by
  unfold cfiLiftPartialHom
  rw [isoCosetPartialHomEquiv_restrict, cfiPartialIsoOfHom_restrict hY]

/-- **Lemma 6.7 (`lem:cfi-p-solution`)**: If `L^{rk, Γ^[r]}_CSP(B)` has a `p`-solution `Φ`, then
`L^{k, Sym_d^[2]}_CSP(BI(CFI_A(Γ, B); CFI_B(Γ, B)))` has a `p`-solution `Ψ` assigning
`Ψ(x_{Y, f̂}) = Φ(x_{Ŷ, f})` and `0` to all non-corresponding partial homomorphisms. -/
theorem lem_cfi_p_solution {Γ : Type} [Group Γ] [Finite Γ] {r : ℕ} (hr : 1 ≤ r)
    {B : Type} [Finite B] [(CosetLang Γ r).Structure B]
    (d k p : ℕ) (hd2 : 2 ≤ d) (hdA : HasColorClassSizeLe (cfiStructA Γ r B) d)
    (Φ : let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
      CSPVar (CosetLang Γ r) B Γ (r * k) → ℚ)
    (hΦ : let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
      let _ : Fintype Γ := Fintype.ofFinite Γ
      IsPSolution p (widthKSystem (CosetLang Γ r) B Γ (r * k)) Φ) :
    let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
    let _ : (CosetLang (Equiv.Perm (Fin d)) 2).Structure (CFIColor Γ r B) :=
      isoCosetSystem (cfiStructA Γ r B) (cfiStructB Γ r B) d 2 hd2 (by omega) hdA
    let _ : (CosetLang (Equiv.Perm (Fin d)) 2).Structure (Equiv.Perm (Fin d)) :=
      cosetTemplate (Equiv.Perm (Fin d)) 2
    ∃ Ψ : CSPVar (CosetLang (Equiv.Perm (Fin d)) 2) (CFIColor Γ r B) (Equiv.Perm (Fin d)) k → ℚ,
      IsPSolution p (widthKSystem (CosetLang (Equiv.Perm (Fin d)) 2) (CFIColor Γ r B)
        (Equiv.Perm (Fin d)) k) Ψ ∧
      (∀ (Y : {Z : Finset (CFIColor Γ r B) // Z.card ≤ k})
        (f : PartialHom (CosetLang Γ r) (B := B) (A := Γ) (cfiVarSupport Y.1)),
        Ψ ⟨Y, cfiLiftPartialHom d hd2 hdA Y.1 f⟩ =
          Φ ⟨⟨cfiVarSupport Y.1, (card_cfiVarSupport_le hr Y.1).trans
            (Nat.mul_le_mul_left r Y.2)⟩, f⟩) ∧
      (∀ (Y : {Z : Finset (CFIColor Γ r B) // Z.card ≤ k})
        (g : PartialHom (CosetLang (Equiv.Perm (Fin d)) 2) (B := CFIColor Γ r B)
          (A := Equiv.Perm (Fin d)) Y.1),
        (¬ ∃ f : PartialHom (CosetLang Γ r) (B := B) (A := Γ) (cfiVarSupport Y.1),
          cfiLiftPartialHom d hd2 hdA Y.1 f = g) → Ψ ⟨Y, g⟩ = 0) := by
  let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let _ : (CosetLang (Equiv.Perm (Fin d)) 2).Structure (CFIColor Γ r B) :=
    isoCosetSystem (cfiStructA Γ r B) (cfiStructB Γ r B) d 2 hd2 (by omega) hdA
  let _ : (CosetLang (Equiv.Perm (Fin d)) 2).Structure (Equiv.Perm (Fin d)) :=
    cosetTemplate (Equiv.Perm (Fin d)) 2
  exact ⟨_, lift_p_solution_of_map cfiVarSupport
    (fun Y hY ↦ (card_cfiVarSupport_le hr Y).trans (Nat.mul_le_mul_left r hY))
    (fun h ↦ cfiVarSupport_mono h) cfiVarSupport_empty
    (cfiLiftPartialHom d hd2 hdA) (cfiLiftPartialHom_injective d hd2 hdA)
    (fun h f ↦ cfiLiftPartialHom_restrict d hd2 hdA h f) hΦ⟩

/-- **Lemma 6.8 (`lem:cfi-k-consistency`)**: If `f ∈ κ_{rk}(Ŷ)` survives `(rk)`-consistency on
`B`, then the corresponding `f̂ ∈ Hom(BI(CFI_A; CFI_B)[Y], Sym_d^[2])` survives `k`-consistency. -/
theorem lem_cfi_k_consistency {Γ : Type} [Group Γ] [Finite Γ] {r : ℕ} (hr : 1 ≤ r)
    {B : Type} [Finite B] [(CosetLang Γ r).Structure B]
    (d k : ℕ) (hd2 : 2 ≤ d) (hdA : HasColorClassSizeLe (cfiStructA Γ r B) d)
    (Y : {Z : Finset (CFIColor Γ r B) // Z.card ≤ k})
    (f : let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
      PartialHom (CosetLang Γ r) (B := B) (A := Γ) (cfiVarSupport Y.1))
    (hf : let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
      f ∈ kConsistency (CosetLang Γ r) B Γ (r * k)
        ⟨cfiVarSupport Y.1, (card_cfiVarSupport_le hr Y.1).trans (Nat.mul_le_mul_left r Y.2)⟩) :
    let _ : (CosetLang (Equiv.Perm (Fin d)) 2).Structure (CFIColor Γ r B) :=
      isoCosetSystem (cfiStructA Γ r B) (cfiStructB Γ r B) d 2 hd2 (by omega) hdA
    let _ : (CosetLang (Equiv.Perm (Fin d)) 2).Structure (Equiv.Perm (Fin d)) :=
      cosetTemplate (Equiv.Perm (Fin d)) 2
    cfiLiftPartialHom d hd2 hdA Y.1 f ∈
      kConsistency (CosetLang (Equiv.Perm (Fin d)) 2) (CFIColor Γ r B) (Equiv.Perm (Fin d)) k Y :=
  let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
  let _ : (CosetLang (Equiv.Perm (Fin d)) 2).Structure (CFIColor Γ r B) :=
    isoCosetSystem (cfiStructA Γ r B) (cfiStructB Γ r B) d 2 hd2 (by omega) hdA
  let _ : (CosetLang (Equiv.Perm (Fin d)) 2).Structure (Equiv.Perm (Fin d)) :=
    cosetTemplate (Equiv.Perm (Fin d)) 2
  lift_k_consistency_of_map cfiVarSupport
    (fun Y hY ↦ (card_cfiVarSupport_le hr Y).trans (Nat.mul_le_mul_left r hY))
    (fun h ↦ cfiVarSupport_mono h) (cfiLiftPartialHom d hd2 hdA)
    (fun h g ↦ cfiLiftPartialHom_restrict d hd2 hdA h g) Y f hf

/-! ### `OR^ISO` Lifting: Lemmas 6.9 and 6.10 -/

/-- Projection `X|_i ⊆ C i` of a color set `X ⊆ Σ ℓ, C ℓ` of `OR^ISO` onto entry `i`. -/
noncomputable def isoORProjColors {j : ℕ} {C : Fin j → Type} (i : Fin j)
    (X : Finset (Σ ℓ : Fin j, C ℓ)) : Finset (C i) :=
  let _ : DecidableEq (C i) := Classical.decEq (C i)
  X.biUnion fun c ↦ if h : c.1 = i then {h ▸ c.2} else ∅

/-- Membership in `isoORProjColors i X`. -/
theorem mem_isoORProjColors_iff {j : ℕ} {C : Fin j → Type} (i : Fin j)
    (X : Finset (Σ ℓ : Fin j, C ℓ)) (c : C i) :
    c ∈ isoORProjColors i X ↔ (⟨i, c⟩ : Σ ℓ : Fin j, C ℓ) ∈ X := by
  classical
  simp only [isoORProjColors, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨ℓ, x⟩, hxX, hmem⟩
    dsimp only at hmem
    split_ifs at hmem with h
    · subst h
      have hcx : c = x := Finset.mem_singleton.mp hmem
      rwa [hcx]
    · exact False.elim (Finset.notMem_empty c hmem)
  · intro h
    refine ⟨⟨i, c⟩, h, ?_⟩
    simp

/-- Monotonicity of `isoORProjColors`. -/
theorem isoORProjColors_mono {j : ℕ} {C : Fin j → Type} (i : Fin j)
    {X₁ X₂ : Finset (Σ ℓ : Fin j, C ℓ)} (h : X₁ ⊆ X₂) :
    isoORProjColors i X₁ ⊆ isoORProjColors i X₂ := by
  classical
  exact Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- `isoORProjColors i ∅ = ∅`. -/
theorem isoORProjColors_empty {j : ℕ} {C : Fin j → Type} (i : Fin j) :
    isoORProjColors i (∅ : Finset (Σ ℓ : Fin j, C ℓ)) = ∅ := by
  classical
  simp [isoORProjColors]

/-- Cardinality bound `|X|_i| ≤ |X|`. -/
theorem card_isoORProjColors_le {j : ℕ} {C : Fin j → Type} (i : Fin j)
    (X : Finset (Σ ℓ : Fin j, C ℓ)) : (isoORProjColors i X).card ≤ X.card := by
  classical
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ c ∈ X, (if h : c.1 = i then ({h ▸ c.2} : Finset (C i)) else ∅).card
      ≤ ∑ _c ∈ X, 1 := Finset.sum_le_sum fun c _ ↦ by split_ifs <;> simp
    _ = X.card := by simp

private def boolFlipIso {L : Language.{0, 0}} [L.IsRelational] {C : Type*}
    {A B : ColoredStruct L C} {Y : Set C} (φ : ColorIso (A.induce Y) (B.induce Y)) :
    (b : Bool) → ColorIso ((if b then B else A).induce Y) ((if !b then B else A).induce Y)
  | false => φ
  | true => φ.symm

private def parityFlip01 {j : ℕ} (i : Fin j) : ParityBit j 0 ≃ ParityBit j 1 :=
  (flipParityBit i (0 : ZMod 2)).trans (Equiv.cast (by rw [zero_add]))

private theorem parityFlip01_val {j : ℕ} (i : Fin j) (a : ParityBit j 0) :
    (parityFlip01 i a).1 = Function.update a.1 i (!a.1 i) := rfl

private noncomputable def isoOREntryMap {L : Language.{0, 0}} [L.IsRelational]
    {j : ℕ} {C : Fin j → Type} (B₀ B₁ : ∀ ℓ : Fin j, ColoredStruct L (C ℓ))
    (i : Fin j) (X : Finset (Σ ℓ : Fin j, C ℓ))
    (φ : ColorIso ((B₀ i).induce (isoORProjColors i X : Set (C i)))
      ((B₁ i).induce (isoORProjColors i X : Set (C i))))
    (a : ParityBit j 0) (ℓ : Fin j) :
    ColorIso ((isoOREntry B₀ B₁ a.1 ℓ).induce (isoORProjColors ℓ X : Set (C ℓ)))
      ((isoOREntry B₀ B₁ (parityFlip01 i a).1 ℓ).induce (isoORProjColors ℓ X : Set (C ℓ))) :=
  if hℓ : ℓ = i then
    have hup : (parityFlip01 i a).1 ℓ = !a.1 ℓ := by
      rw [parityFlip01_val, hℓ, Function.update_self]
    have hst : isoOREntry B₀ B₁ (parityFlip01 i a).1 ℓ = if !a.1 ℓ then B₁ ℓ else B₀ ℓ := by
      rw [isoOREntry_eq, hup]
    hst.symm ▸ boolFlipIso (hℓ.symm ▸ φ) (a.1 ℓ)
  else
    have hup : (parityFlip01 i a).1 ℓ = a.1 ℓ := by
      rw [parityFlip01_val, Function.update_of_ne hℓ]
    have hst : isoOREntry B₀ B₁ (parityFlip01 i a).1 ℓ = isoOREntry B₀ B₁ a.1 ℓ := by
      rw [isoOREntry_eq, isoOREntry_eq, hup]
    hst.symm ▸ ColorIso.refl ((isoOREntry B₀ B₁ a.1 ℓ).induce (isoORProjColors ℓ X : Set (C ℓ)))

private theorem colorIso_castTarget_toEquiv_val {L : Language.{0, 0}} [L.IsRelational] {C : Type}
    {S T₁ T₂ : ColoredStruct L C} {U : Set C} (hT : T₁ = T₂)
    (φ : ColorIso (S.induce U) (T₁.induce U)) (x : (S.induce U).carrier) :
    ((hT ▸ φ : ColorIso (S.induce U) (T₂.induce U)).toEquiv x).1 ≍ (φ.toEquiv x).1 := by
  subst hT; rfl

private theorem boolFlipIso_false_toEquiv_val {L : Language.{0, 0}} [L.IsRelational] {C : Type}
    {B₀ B₁ : ColoredStruct L C} {U : Set C} (φ : ColorIso (B₀.induce U) (B₁.induce U))
    {b : Bool} (hb : b = false) (x : (B₀.induce U).carrier)
    (hS : (if b then B₁ else B₀) = B₀) :
    ((boolFlipIso φ b).toEquiv (hS.symm ▸ x)).1 ≍ (φ.toEquiv x).1 := by
  subst hb; rfl

private theorem colorIso_castTarget_restrict {L : Language.{0, 0}} [L.IsRelational] {C : Type}
    {S T₁ T₂ : ColoredStruct L C} {U' U : Set C} (hU : U' ⊆ U) (hT : T₁ = T₂)
    (φ : ColorIso (S.induce U) (T₁.induce U)) :
    (hT ▸ φ : ColorIso (S.induce U) (T₂.induce U)).restrict hU =
      (hT ▸ (φ.restrict hU) : ColorIso (S.induce U') (T₂.induce U')) := by
  subst hT; rfl

private theorem isoOREntryMap_apply_eq_self {L : Language.{0, 0}} [L.IsRelational]
    {j : ℕ} {C : Fin j → Type} (B₀ B₁ : ∀ ℓ : Fin j, ColoredStruct L (C ℓ))
    (i : Fin j) (X : Finset (Σ ℓ : Fin j, C ℓ))
    (φ₁ φ₂ : ColorIso ((B₀ i).induce (isoORProjColors i X : Set (C i)))
      ((B₁ i).induce (isoORProjColors i X : Set (C i))))
    (a : ParityBit j 0) (ha : a.1 i = false)
    (x : ((B₀ i).induce (isoORProjColors i X : Set (C i))).carrier)
    (heq : (isoOREntryMap B₀ B₁ i X φ₁ a i).toEquiv ((isoOREntry_false B₀ B₁ ha).symm ▸ x) =
      (isoOREntryMap B₀ B₁ i X φ₂ a i).toEquiv ((isoOREntry_false B₀ B₁ ha).symm ▸ x)) :
    (φ₁.toEquiv x).1 = (φ₂.toEquiv x).1 := by
  have hval : ((isoOREntryMap B₀ B₁ i X φ₁ a i).toEquiv
        ((isoOREntry_false B₀ B₁ ha).symm ▸ x)).1 ≍
      ((isoOREntryMap B₀ B₁ i X φ₂ a i).toEquiv
        ((isoOREntry_false B₀ B₁ ha).symm ▸ x)).1 :=
    heq_of_eq (congrArg Subtype.val heq)
  have hcast : ∀ φ : ColorIso ((B₀ i).induce (isoORProjColors i X : Set (C i)))
        ((B₁ i).induce (isoORProjColors i X : Set (C i))),
      ((isoOREntryMap B₀ B₁ i X φ a i).toEquiv
        ((isoOREntry_false B₀ B₁ ha).symm ▸ x)).1 ≍
      (φ.toEquiv x).1 := fun φ ↦ by
    unfold isoOREntryMap
    rw [dite_eq_left_of_eq_true (eq_true rfl)]
    exact (colorIso_castTarget_toEquiv_val (S := isoOREntry B₀ B₁ a.1 i) _ _ _).trans
      (boolFlipIso_false_toEquiv_val φ ha x (by simp [ha]))
  exact eq_of_heq ((hcast φ₁).symm.trans (hval.trans (hcast φ₂)))

private theorem boolFlipIso_restrict {L : Language.{0, 0}} [L.IsRelational] {C : Type}
    {B₀ B₁ : ColoredStruct L C} {U' U : Set C} (hU : U' ⊆ U)
    (φ : ColorIso (B₀.induce U) (B₁.induce U)) (b : Bool) :
    (boolFlipIso φ b).restrict hU = boolFlipIso (φ.restrict hU) b := by
  cases b <;> apply ColorIso.ext <;> ext x <;> rfl

private theorem isoOREntryMap_restrict {L : Language.{0, 0}} [L.IsRelational]
    {j : ℕ} {C : Fin j → Type} (B₀ B₁ : ∀ ℓ : Fin j, ColoredStruct L (C ℓ))
    (i : Fin j) {X' X : Finset (Σ ℓ : Fin j, C ℓ)} (hX : X' ⊆ X)
    (φ : ColorIso ((B₀ i).induce (isoORProjColors i X : Set (C i)))
      ((B₁ i).induce (isoORProjColors i X : Set (C i))))
    (a : ParityBit j 0) (ℓ : Fin j) :
    (isoOREntryMap B₀ B₁ i X φ a ℓ).restrict (Finset.coe_subset.mpr (isoORProjColors_mono ℓ hX)) =
      isoOREntryMap B₀ B₁ i X'
        (φ.restrict (Finset.coe_subset.mpr (isoORProjColors_mono i hX))) a ℓ := by
  unfold isoOREntryMap
  by_cases hℓ : ℓ = i
  · subst hℓ
    rw [dite_eq_left_of_eq_true (eq_true rfl), dite_eq_left_of_eq_true (eq_true rfl)]
    refine (colorIso_castTarget_restrict (S := isoOREntry B₀ B₁ a.1 ℓ)
      (Finset.coe_subset.mpr (isoORProjColors_mono ℓ hX)) _ _).trans ?_
    congr 1
    exact boolFlipIso_restrict (Finset.coe_subset.mpr (isoORProjColors_mono ℓ hX)) φ (a.1 ℓ)
  · rw [dite_eq_right_of_eq_false (eq_false hℓ), dite_eq_right_of_eq_false (eq_false hℓ),
      colorIso_castTarget_restrict]
    congr 1

/-- The extension operator `ι_i^X : Iso(B₀ i[X|_i], B₁ i[X|_i]) → Iso(C^0[X], C^1[X])`
(Section 6.3). -/
noncomputable def isoORLiftPartialIso {L : Language.{0, 0}} [L.IsRelational]
    {j : ℕ} {C : Fin j → Type} (B₀ B₁ : ∀ ℓ : Fin j, ColoredStruct L (C ℓ))
    (i : Fin j) (X : Finset (Σ ℓ : Fin j, C ℓ))
    (φ : ColorIso ((B₀ i).induce (isoORProjColors i X : Set (C i)))
      ((B₁ i).induce (isoORProjColors i X : Set (C i)))) :
    ColorIso ((isoORStruct B₀ B₁ 0).induce (X : Set (Σ ℓ : Fin j, C ℓ)))
      ((isoORStruct B₀ B₁ 1).induce (X : Set (Σ ℓ : Fin j, C ℓ))) :=
  let flip := parityFlip01 i
  let mapEntry := isoOREntryMap B₀ B₁ i X φ
  let mapEntryInv : ∀ (b : ParityBit j 1) (ℓ : Fin j),
      ColorIso ((isoOREntry B₀ B₁ b.1 ℓ).induce (isoORProjColors ℓ X : Set (C ℓ)))
        ((isoOREntry B₀ B₁ (flip.symm b).1 ℓ).induce (isoORProjColors ℓ X : Set (C ℓ))) :=
    fun b ℓ ↦ (congrArg Subtype.val (flip.apply_symm_apply b)) ▸ (mapEntry (flip.symm b) ℓ).symm
  have hinv_left : ∀ (a : ParityBit j 0) (ℓ : Fin j)
      (x : ((isoOREntry B₀ B₁ a.1 ℓ).induce (isoORProjColors ℓ X : Set (C ℓ))).carrier),
      (⟨⟨flip.symm (flip a), ⟨ℓ, ((mapEntryInv (flip a) ℓ).toEquiv
          ((mapEntry a ℓ).toEquiv x)).1⟩⟩,
        (mem_isoORProjColors_iff ℓ X _).mp
          ((mapEntryInv (flip a) ℓ).toEquiv ((mapEntry a ℓ).toEquiv x)).2⟩ :
        ((isoORStruct B₀ B₁ 0).induce (X : Set (Σ ℓ, C ℓ))).carrier) =
        ⟨⟨a, ⟨ℓ, x.1⟩⟩, (mem_isoORProjColors_iff ℓ X _).mp x.2⟩ := by
    intro a ℓ x
    apply Subtype.ext
    have h3 : ∀ (a' : ParityBit j 0) (ha' : flip a' = flip a),
        (⟨a', ⟨ℓ, (((congrArg Subtype.val ha' ▸ (mapEntry a' ℓ).symm :
          ColorIso ((isoOREntry B₀ B₁ (flip a).1 ℓ).induce (isoORProjColors ℓ X : Set (C ℓ)))
            ((isoOREntry B₀ B₁ a'.1 ℓ).induce (isoORProjColors ℓ X : Set (C ℓ))))).toEquiv
          ((mapEntry a ℓ).toEquiv x)).1⟩⟩ : (isoORStruct B₀ B₁ 0).carrier) = ⟨a, ⟨ℓ, x.1⟩⟩ := by
      intro a' ha'
      have heq : a' = a := flip.injective ha'
      subst heq
      simp only [ColorIso.symm_toEquiv, Equiv.symm_apply_apply]
    exact h3 (flip.symm (flip a)) (flip.apply_symm_apply (flip a))
  have hinv_right : ∀ (b : ParityBit j 1) (ℓ : Fin j)
      (y : ((isoOREntry B₀ B₁ b.1 ℓ).induce (isoORProjColors ℓ X : Set (C ℓ))).carrier),
      (⟨⟨flip (flip.symm b), ⟨ℓ, ((mapEntry (flip.symm b) ℓ).toEquiv
          ((mapEntryInv b ℓ).toEquiv y)).1⟩⟩,
        (mem_isoORProjColors_iff ℓ X _).mp
          ((mapEntry (flip.symm b) ℓ).toEquiv ((mapEntryInv b ℓ).toEquiv y)).2⟩ :
        ((isoORStruct B₀ B₁ 1).induce (X : Set (Σ ℓ, C ℓ))).carrier) =
        ⟨⟨b, ⟨ℓ, y.1⟩⟩, (mem_isoORProjColors_iff ℓ X _).mp y.2⟩ := by
    intro b ℓ y
    apply Subtype.ext
    have h3 : ∀ (a : ParityBit j 0) (ha : flip a = b),
        (⟨flip a, ⟨ℓ, ((mapEntry a ℓ).toEquiv
          (((congrArg Subtype.val ha ▸ (mapEntry a ℓ).symm :
            ColorIso ((isoOREntry B₀ B₁ b.1 ℓ).induce (isoORProjColors ℓ X : Set (C ℓ)))
              ((isoOREntry B₀ B₁ a.1 ℓ).induce
                (isoORProjColors ℓ X : Set (C ℓ))))).toEquiv y)).1⟩⟩ :
          (isoORStruct B₀ B₁ 1).carrier) = ⟨b, ⟨ℓ, y.1⟩⟩ := by
      intro a ha
      subst ha
      simp only [ColorIso.symm_toEquiv, Equiv.apply_symm_apply]
    exact h3 (flip.symm b) (flip.apply_symm_apply b)
  let eFwd : ((isoORStruct B₀ B₁ 0).induce (X : Set (Σ ℓ, C ℓ))).carrier →
      ((isoORStruct B₀ B₁ 1).induce (X : Set (Σ ℓ, C ℓ))).carrier := fun v ↦
    match v with
    | ⟨⟨a, ⟨ℓ, x⟩⟩, hv⟩ =>
      let y := (mapEntry a ℓ).toEquiv ⟨x, (mem_isoORProjColors_iff ℓ X _).mpr hv⟩
      ⟨⟨flip a, ⟨ℓ, y.1⟩⟩, (mem_isoORProjColors_iff ℓ X _).mp y.2⟩
  let eInv : ((isoORStruct B₀ B₁ 1).induce (X : Set (Σ ℓ, C ℓ))).carrier →
      ((isoORStruct B₀ B₁ 0).induce (X : Set (Σ ℓ, C ℓ))).carrier := fun v ↦
    match v with
    | ⟨⟨b, ⟨ℓ, y⟩⟩, hv⟩ =>
      let x := (mapEntryInv b ℓ).toEquiv ⟨y, (mem_isoORProjColors_iff ℓ X _).mpr hv⟩
      ⟨⟨flip.symm b, ⟨ℓ, x.1⟩⟩, (mem_isoORProjColors_iff ℓ X _).mp x.2⟩
  have hinv_eFwd : ∀ v, eInv (eFwd v) = v := fun ⟨⟨a, ⟨ℓ, x⟩⟩, hv⟩ ↦
    hinv_left a ℓ ⟨x, (mem_isoORProjColors_iff ℓ X _).mpr hv⟩
  have hinv_eInv : ∀ v, eFwd (eInv v) = v := fun ⟨⟨b, ⟨ℓ, y⟩⟩, hv⟩ ↦
    hinv_right b ℓ ⟨y, (mem_isoORProjColors_iff ℓ X _).mpr hv⟩
  { toEquiv :=
      { toFun := eFwd
        invFun := eInv
        left_inv := hinv_eFwd
        right_inv := hinv_eInv }
    map_color := fun ⟨⟨a, ⟨ℓ, x⟩⟩, hv⟩ ↦
      Sigma.ext rfl
        (heq_of_eq ((mapEntry a ℓ).map_color ⟨x, (mem_isoORProjColors_iff ℓ X _).mpr hv⟩))
    map_rel := fun {n} R xs ↦ by
      constructor
      · rintro ⟨b, ys, hxs, hrel⟩
        let a := flip.symm b
        have hxs' : ∀ m, (eFwd (xs m)).1 = ⟨b, ys m⟩ := fun m ↦ hxs m
        have hys_mem : ∀ m, (⟨(ys m).1, (isoOREntry B₀ B₁ b.1 (ys m).1).color (ys m).2⟩ :
            Σ ℓ, C ℓ) ∈ X := fun m ↦ by
          have hm : (eFwd (xs m)).1 = ⟨b, ys m⟩ := hxs' m
          have hcol : (isoORStruct B₀ B₁ 1).color ⟨b, ys m⟩ = (isoORStruct B₀ B₁ 1).color
              (eFwd (xs m)).1 := congrArg (isoORStruct B₀ B₁ 1).color hm.symm
          change (isoORStruct B₀ B₁ 1).color ⟨b, ys m⟩ ∈ X
          rw [hcol]
          exact (eFwd (xs m)).2
        refine ⟨a, fun m ↦ ⟨(ys m).1, ((mapEntryInv b (ys m).1).toEquiv
            ⟨(ys m).2, (mem_isoORProjColors_iff (ys m).1 X _).mpr (hys_mem m)⟩).1⟩,
          fun m ↦ ?_, ?_⟩
        · have hm : eFwd (xs m) = ⟨⟨b, ys m⟩, hys_mem m⟩ := Subtype.ext (hxs' m)
          have h1 : (xs m).1 = (eInv ⟨⟨b, ys m⟩, hys_mem m⟩).1 :=
            congrArg Subtype.val ((hinv_eFwd (xs m)).symm.trans (congrArg eInv hm))
          refine h1.trans ?_
          have hstep : ∀ (p : (seqEncode (isoOREntry B₀ B₁ b.1)).carrier)
              (hp : (isoORStruct B₀ B₁ 1).color ⟨b, p⟩ ∈ X),
              (eInv ⟨⟨b, p⟩, hp⟩).1 =
                ⟨a, ⟨p.1, ((mapEntryInv b p.1).toEquiv
                  ⟨p.2, (mem_isoORProjColors_iff p.1 X _).mpr hp⟩).1⟩⟩ := fun ⟨ℓy, zy⟩ _ ↦ rfl
          exact hstep (ys m) (hys_mem m)
        · match n, R with
          | _, .orig R₀ =>
            obtain ⟨ℓ, zs, hys, hR⟩ := hrel
            have hzs_mem : ∀ m, (isoOREntry B₀ B₁ b.1 ℓ).color (zs m) ∈ isoORProjColors ℓ X :=
              fun m ↦ by
                have hm := hys_mem m
                have h1 : (seqEncode (isoOREntry B₀ B₁ b.1)).color (ys m) =
                    ⟨ℓ, (isoOREntry B₀ B₁ b.1 ℓ).color (zs m)⟩ := by rw [hys m]; rfl
                exact (mem_isoORProjColors_iff ℓ X _).mpr (h1 ▸ hm)
            refine ⟨ℓ, fun m ↦ ((mapEntryInv b ℓ).toEquiv ⟨zs m, hzs_mem m⟩).1, fun m ↦ ?_, ?_⟩
            · have hstep : ∀ (p : (seqEncode (isoOREntry B₀ B₁ b.1)).carrier)
                  (hp : (⟨p.1, (isoOREntry B₀ B₁ b.1 p.1).color p.2⟩ : Σ ℓ', C ℓ') ∈ X),
                  p = ⟨ℓ, zs m⟩ →
                  (⟨p.1, ((mapEntryInv b p.1).toEquiv
                      ⟨p.2, (mem_isoORProjColors_iff p.1 X _).mpr hp⟩).1⟩ :
                    (seqEncode (isoOREntry B₀ B₁ a.1)).carrier) =
                  ⟨ℓ, ((mapEntryInv b ℓ).toEquiv ⟨zs m, hzs_mem m⟩).1⟩ := by
                rintro p hp rfl; rfl
              exact hstep (ys m) (hys_mem m) (hys m)
            · exact ((mapEntryInv b ℓ).map_rel R₀ (fun m ↦ ⟨zs m, hzs_mem m⟩)).mpr hR
          | 2, .sameEntry => exact hrel
          | 2, .ltEntry => exact hrel
      · rintro ⟨a, ys, hxs, hrel⟩
        have hxs' : ∀ m, (xs m).1 = ⟨a, ys m⟩ := fun m ↦ hxs m
        have hys_mem : ∀ m, (⟨(ys m).1, (isoOREntry B₀ B₁ a.1 (ys m).1).color (ys m).2⟩ :
            Σ ℓ, C ℓ) ∈ X := fun m ↦ by
          have hcol : (isoORStruct B₀ B₁ 0).color ⟨a, ys m⟩ = (isoORStruct B₀ B₁ 0).color
              (xs m).1 := congrArg (isoORStruct B₀ B₁ 0).color (hxs' m).symm
          change (isoORStruct B₀ B₁ 0).color ⟨a, ys m⟩ ∈ X
          rw [hcol]
          exact (xs m).2
        refine ⟨flip a, fun m ↦ ⟨(ys m).1, ((mapEntry a (ys m).1).toEquiv
            ⟨(ys m).2, (mem_isoORProjColors_iff (ys m).1 X _).mpr (hys_mem m)⟩).1⟩,
          fun m ↦ ?_, ?_⟩
        · have hm : xs m = ⟨⟨a, ys m⟩, hys_mem m⟩ := Subtype.ext (hxs' m)
          change (eFwd (xs m)).1 = _
          rw [hm]
          have hstep : ∀ (p : (seqEncode (isoOREntry B₀ B₁ a.1)).carrier)
              (hp : (isoORStruct B₀ B₁ 0).color ⟨a, p⟩ ∈ X),
              (eFwd ⟨⟨a, p⟩, hp⟩).1 =
                ⟨flip a, ⟨p.1, ((mapEntry a p.1).toEquiv
                  ⟨p.2, (mem_isoORProjColors_iff p.1 X _).mpr hp⟩).1⟩⟩ := fun ⟨ℓy, zy⟩ _ ↦ rfl
          exact hstep (ys m) (hys_mem m)
        · match n, R with
          | _, .orig R₀ =>
            obtain ⟨ℓ, zs, hys, hR⟩ := hrel
            have hzs_mem : ∀ m, (isoOREntry B₀ B₁ a.1 ℓ).color (zs m) ∈ isoORProjColors ℓ X :=
              fun m ↦ by
                have hm := hys_mem m
                have h1 : (seqEncode (isoOREntry B₀ B₁ a.1)).color (ys m) =
                    ⟨ℓ, (isoOREntry B₀ B₁ a.1 ℓ).color (zs m)⟩ := by rw [hys m]; rfl
                exact (mem_isoORProjColors_iff ℓ X _).mpr (h1 ▸ hm)
            refine ⟨ℓ, fun m ↦ ((mapEntry a ℓ).toEquiv ⟨zs m, hzs_mem m⟩).1, fun m ↦ ?_, ?_⟩
            · have hstep : ∀ (p : (seqEncode (isoOREntry B₀ B₁ a.1)).carrier)
                  (hp : (⟨p.1, (isoOREntry B₀ B₁ a.1 p.1).color p.2⟩ : Σ ℓ', C ℓ') ∈ X),
                  p = ⟨ℓ, zs m⟩ →
                  (⟨p.1, ((mapEntry a p.1).toEquiv
                      ⟨p.2, (mem_isoORProjColors_iff p.1 X _).mpr hp⟩).1⟩ :
                    (seqEncode (isoOREntry B₀ B₁ (flip a).1)).carrier) =
                  ⟨ℓ, ((mapEntry a ℓ).toEquiv ⟨zs m, hzs_mem m⟩).1⟩ := by
                rintro p hp rfl; rfl
              exact hstep (ys m) (hys_mem m) (hys m)
            · exact ((mapEntry a ℓ).map_rel R₀ (fun m ↦ ⟨zs m, hzs_mem m⟩)).mpr hR
          | 2, .sameEntry => exact hrel
          | 2, .ltEntry => exact hrel }

private theorem isoORLiftPartialIso_injective {L : Language.{0, 0}} [L.IsRelational]
    {j : ℕ} {C : Fin j → Type} (B₀ B₁ : ∀ ℓ : Fin j, ColoredStruct L (C ℓ))
    (i : Fin j) (X : Finset (Σ ℓ : Fin j, C ℓ)) :
    Function.Injective (isoORLiftPartialIso B₀ B₁ i X) := by
  intro φ₁ φ₂ heq
  apply ColorIso.ext
  ext x
  let a0 : ParityBit j 0 := ⟨fun _ ↦ false, by simp⟩
  let u : ((isoORStruct B₀ B₁ 0).induce (X : Set (Σ ℓ, C ℓ))).carrier :=
    ⟨⟨a0, ⟨i, x.1⟩⟩, (mem_isoORProjColors_iff i X _).mp x.2⟩
  have hv := congrArg (fun ψ : ColorIso ((isoORStruct B₀ B₁ 0).induce (X : Set _))
      ((isoORStruct B₀ B₁ 1).induce (X : Set _)) ↦ (ψ.toEquiv u).1) heq
  dsimp only [isoORLiftPartialIso, u] at hv
  have h1 := eq_of_heq (Sigma.mk.inj_iff.mp hv).2
  have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
  have h3 : (isoOREntryMap B₀ B₁ i X φ₁ a0 i).toEquiv
      ((isoOREntry_false B₀ B₁ (by rfl : a0.1 i = false)).symm ▸ x) =
      (isoOREntryMap B₀ B₁ i X φ₂ a0 i).toEquiv
      ((isoOREntry_false B₀ B₁ (by rfl : a0.1 i = false)).symm ▸ x) :=
    Subtype.ext h2
  exact Subtype.ext (isoOREntryMap_apply_eq_self B₀ B₁ i X φ₁ φ₂ a0 rfl x h3)

private theorem isoORLiftPartialIso_restrict {L : Language.{0, 0}} [L.IsRelational]
    {j : ℕ} {C : Fin j → Type} (B₀ B₁ : ∀ ℓ : Fin j, ColoredStruct L (C ℓ))
    (i : Fin j) {X' X : Finset (Σ ℓ : Fin j, C ℓ)} (hX : X' ⊆ X)
    (φ : ColorIso ((B₀ i).induce (isoORProjColors i X : Set (C i)))
      ((B₁ i).induce (isoORProjColors i X : Set (C i)))) :
    (isoORLiftPartialIso B₀ B₁ i X φ).restrict (Finset.coe_subset.mpr hX) =
      isoORLiftPartialIso B₀ B₁ i X'
        (φ.restrict (Finset.coe_subset.mpr (isoORProjColors_mono i hX))) := by
  apply ColorIso.ext
  ext ⟨⟨a, ⟨ℓ, x⟩⟩, hx⟩
  apply Subtype.ext
  change (⟨parityFlip01 i a, ⟨ℓ, ((isoOREntryMap B₀ B₁ i X φ a ℓ).toEquiv
      ⟨x, (mem_isoORProjColors_iff ℓ X _).mpr (Finset.coe_subset.mpr hX hx)⟩).1⟩⟩ :
      (isoORStruct B₀ B₁ 1).carrier) =
    ⟨parityFlip01 i a, ⟨ℓ, ((isoOREntryMap B₀ B₁ i X'
      (φ.restrict (Finset.coe_subset.mpr (isoORProjColors_mono i hX))) a ℓ).toEquiv
      ⟨x, (mem_isoORProjColors_iff ℓ X' _).mpr hx⟩).1⟩⟩
  have hres := isoOREntryMap_restrict B₀ B₁ i hX φ a ℓ
  let x' : ((isoOREntry B₀ B₁ a.1 ℓ).induce (isoORProjColors ℓ X' : Set (C ℓ))).carrier :=
    ⟨x, (mem_isoORProjColors_iff ℓ X' _).mpr hx⟩
  have hval := congrArg (fun ψ : ColorIso
      ((isoOREntry B₀ B₁ a.1 ℓ).induce (isoORProjColors ℓ X' : Set (C ℓ)))
      ((isoOREntry B₀ B₁ (parityFlip01 i a).1 ℓ).induce (isoORProjColors ℓ X' : Set (C ℓ))) ↦
      (ψ.toEquiv x').1) hres
  exact congrArg (fun z ↦ (⟨parityFlip01 i a, ⟨ℓ, z⟩⟩ : (isoORStruct B₀ B₁ 1).carrier)) hval

/-- Helper: `isoORStruct` preserves `SameColorSizes` when every entry does. -/
theorem isoORStruct_sameColorSizes {L : Language.{0, 0}} {j : ℕ} (hj : 1 ≤ j)
    {C : Fin j → Type} (B₀ B₁ : ∀ ℓ : Fin j, ColoredStruct L (C ℓ))
    [∀ ℓ, Finite (B₀ ℓ).carrier] [∀ ℓ, Finite (B₁ ℓ).carrier]
    (hsz : ∀ ℓ, SameColorSizes (B₀ ℓ) (B₁ ℓ)) :
    SameColorSizes (isoORStruct B₀ B₁ 0) (isoORStruct B₀ B₁ 1) := fun c ↦ by
  rw [isoORStruct_colorClassSize_eq hj B₀ B₁ hsz 0 c,
    isoORStruct_colorClassSize_eq hj B₀ B₁ hsz 1 c]

/-- Helper: `HasColorClassSizeLe (B₀ i) d` from `HasColorClassSizeLe (isoORStruct B₀ B₁ 0) d`. -/
theorem hasColorClassSizeLe_entry_of_isoOR {L : Language.{0, 0}} {j : ℕ} (hj : 1 ≤ j)
    {C : Fin j → Type} (B₀ B₁ : ∀ ℓ : Fin j, ColoredStruct L (C ℓ))
    [∀ ℓ, Finite (B₀ ℓ).carrier] [∀ ℓ, Finite (B₁ ℓ).carrier]
    (hsz : ∀ ℓ, SameColorSizes (B₀ ℓ) (B₁ ℓ)) {d : ℕ}
    (hd : HasColorClassSizeLe (isoORStruct B₀ B₁ 0) d) (i : Fin j) :
    HasColorClassSizeLe (B₀ i) d := fun c ↦ by
  have h := hd ⟨i, c⟩
  rw [isoORStruct_colorClassSize_eq hj B₀ B₁ hsz 0 ⟨i, c⟩] at h
  have hpos : 1 ≤ 2 ^ (j - 1) := Nat.one_le_pow _ _ (by omega)
  exact (Nat.le_mul_of_pos_left _ hpos).trans h

/-- `SeqLang L` has no relations of arity `> r` whenever `L` has none (for `r ≥ 2`). -/
theorem seqLang_empty_gt {L : Language.{0, 0}} {r : ℕ} (hr : 2 ≤ r)
    (har : ∀ n, r < n → IsEmpty (L.Relations n)) :
    ∀ n, r < n → IsEmpty ((SeqLang L).Relations n) := fun n hn ↦
  ⟨fun R ↦ match n, R with
    | _, .orig R₀ => (har _ hn).elim R₀
    | 2, .sameEntry => by omega
    | 2, .ltEntry => by omega⟩

/-- The partial homomorphism `g : BI(C^0; C^1)[X] → Sym_d^[r]` corresponding to
`f : BI(B₀ i; B₁ i)[X|_i] → Sym_d^[r]` via `ι_i^X` (Section 6.3). -/
noncomputable def isoORLiftPartialHom {L : Language.{0, 0}} [L.IsRelational]
    [IsEmpty (L.Relations 0)] {j : ℕ} (hj : 1 ≤ j) {C : Fin j → Type}
    (B₀ B₁ : ∀ ℓ : Fin j, ColoredStruct L (C ℓ))
    [∀ ℓ, Finite (B₀ ℓ).carrier] [∀ ℓ, Finite (B₁ ℓ).carrier]
    (d r : ℕ) (hd2 : 2 ≤ d) (hr : 2 ≤ r) (har : ∀ n, r < n → IsEmpty (L.Relations n))
    (hsz : ∀ ℓ, SameColorSizes (B₀ ℓ) (B₁ ℓ))
    (hdC : HasColorClassSizeLe (isoORStruct B₀ B₁ 0) d)
    (i : Fin j) (X : Finset (Σ ℓ : Fin j, C ℓ))
    (f : let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (C i) :=
        isoCosetSystem (B₀ i) (B₁ i) d r hd2 (by omega)
          (hasColorClassSizeLe_entry_of_isoOR hj B₀ B₁ hsz hdC i)
      let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (Equiv.Perm (Fin d)) :=
        cosetTemplate (Equiv.Perm (Fin d)) r
      PartialHom (CosetLang (Equiv.Perm (Fin d)) r) (B := C i) (A := Equiv.Perm (Fin d))
        (isoORProjColors i X)) :
    let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (Σ ℓ : Fin j, C ℓ) :=
      isoCosetSystem (isoORStruct B₀ B₁ 0) (isoORStruct B₀ B₁ 1) d r hd2 (by omega) hdC
    let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (Equiv.Perm (Fin d)) :=
      cosetTemplate (Equiv.Perm (Fin d)) r
    PartialHom (CosetLang (Equiv.Perm (Fin d)) r) (B := Σ ℓ : Fin j, C ℓ)
      (A := Equiv.Perm (Fin d)) X :=
  (isoCosetPartialHomEquiv (isoORStruct B₀ B₁ 0) (isoORStruct B₀ B₁ 1) d r hd2 (by omega)
    (seqLang_empty_gt hr har) hdC (isoORStruct_sameColorSizes hj B₀ B₁ hsz) X).symm
    (isoORLiftPartialIso B₀ B₁ i X
      ((isoCosetPartialHomEquiv (B₀ i) (B₁ i) d r hd2 (by omega) har
        (hasColorClassSizeLe_entry_of_isoOR hj B₀ B₁ hsz hdC i) (hsz i) (isoORProjColors i X)) f))

private theorem isoORLiftPartialHom_injective {L : Language.{0, 0}} [L.IsRelational]
    [IsEmpty (L.Relations 0)] {j : ℕ} (hj : 1 ≤ j) {C : Fin j → Type}
    (B₀ B₁ : ∀ ℓ : Fin j, ColoredStruct L (C ℓ))
    [∀ ℓ, Finite (B₀ ℓ).carrier] [∀ ℓ, Finite (B₁ ℓ).carrier]
    (d r : ℕ) (hd2 : 2 ≤ d) (hr : 2 ≤ r) (har : ∀ n, r < n → IsEmpty (L.Relations n))
    (hsz : ∀ ℓ, SameColorSizes (B₀ ℓ) (B₁ ℓ))
    (hdC : HasColorClassSizeLe (isoORStruct B₀ B₁ 0) d)
    (i : Fin j) (X : Finset (Σ ℓ : Fin j, C ℓ)) :
    Function.Injective (isoORLiftPartialHom hj B₀ B₁ d r hd2 hr har hsz hdC i X) := by
  intro f₁ f₂ h
  exact Equiv.injective _ (isoORLiftPartialIso_injective B₀ B₁ i X (Equiv.injective _ h))

private theorem isoORLiftPartialHom_restrict {L : Language.{0, 0}} [L.IsRelational]
    [IsEmpty (L.Relations 0)] {j : ℕ} (hj : 1 ≤ j) {C : Fin j → Type}
    (B₀ B₁ : ∀ ℓ : Fin j, ColoredStruct L (C ℓ))
    [∀ ℓ, Finite (B₀ ℓ).carrier] [∀ ℓ, Finite (B₁ ℓ).carrier]
    (d r : ℕ) (hd2 : 2 ≤ d) (hr : 2 ≤ r) (har : ∀ n, r < n → IsEmpty (L.Relations n))
    (hsz : ∀ ℓ, SameColorSizes (B₀ ℓ) (B₁ ℓ))
    (hdC : HasColorClassSizeLe (isoORStruct B₀ B₁ 0) d)
    (i : Fin j) {X' X : Finset (Σ ℓ : Fin j, C ℓ)} (hX : X' ⊆ X)
    (f : let _ := isoCosetSystem (B₀ i) (B₁ i) d r hd2 (by omega)
            (hasColorClassSizeLe_entry_of_isoOR hj B₀ B₁ hsz hdC i)
      let _ := cosetTemplate (Equiv.Perm (Fin d)) r
      PartialHom (CosetLang (Equiv.Perm (Fin d)) r) (B := C i) (A := Equiv.Perm (Fin d))
        (isoORProjColors i X)) :
    let _ := isoCosetSystem (B₀ i) (B₁ i) d r hd2 (by omega)
      (hasColorClassSizeLe_entry_of_isoOR hj B₀ B₁ hsz hdC i)
    let _ := isoCosetSystem (isoORStruct B₀ B₁ 0) (isoORStruct B₀ B₁ 1) d r hd2 (by omega) hdC
    let _ := cosetTemplate (Equiv.Perm (Fin d)) r
    (isoORLiftPartialHom hj B₀ B₁ d r hd2 hr har hsz hdC i X f).restrict hX =
      isoORLiftPartialHom hj B₀ B₁ d r hd2 hr har hsz hdC i X'
        (f.restrict (isoORProjColors_mono i hX)) := by
  unfold isoORLiftPartialHom
  rw [isoCosetPartialHomEquiv_restrict, isoORLiftPartialIso_restrict B₀ B₁ i hX]
  congr 2
  have h1 := isoCosetPartialHomEquiv_restrict (B₀ i) (B₁ i) d r hd2 (by omega) har
    (hasColorClassSizeLe_entry_of_isoOR hj B₀ B₁ hsz hdC i) (hsz i)
    (isoORProjColors_mono i hX)
    ((isoCosetPartialHomEquiv (B₀ i) (B₁ i) d r hd2 (by omega) har
      (hasColorClassSizeLe_entry_of_isoOR hj B₀ B₁ hsz hdC i) (hsz i) (isoORProjColors i X)) f)
  simp only [Equiv.symm_apply_apply] at h1
  exact ((Equiv.eq_symm_apply _).mp h1).symm

/-- **Lemma 6.9 (`lem:or-construction-p-solution`)**: If for some `i : Fin j`,
`L^{k, Sym_d^[r]}_CSP(BI(B₀ i; B₁ i))` has a `p`-solution `Φ`, then
`L^{k, Sym_d^[r]}_CSP(BI(C^0; C^1))` has a `p`-solution `Ψ` satisfying
`Ψ(x_{X, isoORLiftPartialHom i X f}) = Φ(x_{X|_i, f})` and `0` elsewhere. -/
theorem lem_or_construction_p_solution {L : Language.{0, 0}} [L.IsRelational]
    [IsEmpty (L.Relations 0)] {j : ℕ} (hj : 1 ≤ j) {C : Fin j → Type}
    (B₀ B₁ : ∀ ℓ : Fin j, ColoredStruct L (C ℓ))
    [∀ ℓ, Finite (B₀ ℓ).carrier] [∀ ℓ, Finite (B₁ ℓ).carrier]
    (d r k p : ℕ) (hd2 : 2 ≤ d) (hr : 2 ≤ r) (har : ∀ n, r < n → IsEmpty (L.Relations n))
    (hsz : ∀ ℓ, SameColorSizes (B₀ ℓ) (B₁ ℓ))
    (hdC : HasColorClassSizeLe (isoORStruct B₀ B₁ 0) d) (i : Fin j)
    (Φ : let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (C i) :=
          isoCosetSystem (B₀ i) (B₁ i) d r hd2 (by omega)
            (hasColorClassSizeLe_entry_of_isoOR hj B₀ B₁ hsz hdC i)
      let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (Equiv.Perm (Fin d)) :=
          cosetTemplate (Equiv.Perm (Fin d)) r
      CSPVar (CosetLang (Equiv.Perm (Fin d)) r) (C i) (Equiv.Perm (Fin d)) k → ℚ)
    (hΦ : let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (C i) :=
          isoCosetSystem (B₀ i) (B₁ i) d r hd2 (by omega)
            (hasColorClassSizeLe_entry_of_isoOR hj B₀ B₁ hsz hdC i)
      let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (Equiv.Perm (Fin d)) :=
          cosetTemplate (Equiv.Perm (Fin d)) r
      IsPSolution p (widthKSystem (CosetLang (Equiv.Perm (Fin d)) r) (C i)
        (Equiv.Perm (Fin d)) k) Φ) :
    let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (C i) :=
      isoCosetSystem (B₀ i) (B₁ i) d r hd2 (by omega)
        (hasColorClassSizeLe_entry_of_isoOR hj B₀ B₁ hsz hdC i)
    let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (Σ ℓ : Fin j, C ℓ) :=
      isoCosetSystem (isoORStruct B₀ B₁ 0) (isoORStruct B₀ B₁ 1) d r hd2 (by omega) hdC
    let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (Equiv.Perm (Fin d)) :=
      cosetTemplate (Equiv.Perm (Fin d)) r
    ∃ Ψ : CSPVar (CosetLang (Equiv.Perm (Fin d)) r) (Σ ℓ : Fin j, C ℓ) (Equiv.Perm (Fin d)) k → ℚ,
      IsPSolution p (widthKSystem (CosetLang (Equiv.Perm (Fin d)) r) (Σ ℓ : Fin j, C ℓ)
        (Equiv.Perm (Fin d)) k) Ψ ∧
      (∀ (X : {Z : Finset (Σ ℓ : Fin j, C ℓ) // Z.card ≤ k})
        (f : PartialHom (CosetLang (Equiv.Perm (Fin d)) r) (B := C i) (A := Equiv.Perm (Fin d))
          (isoORProjColors i X.1)),
        Ψ ⟨X, isoORLiftPartialHom hj B₀ B₁ d r hd2 hr har hsz hdC i X.1 f⟩ =
          Φ ⟨⟨isoORProjColors i X.1, (card_isoORProjColors_le i X.1).trans X.2⟩, f⟩) ∧
      (∀ (X : {Z : Finset (Σ ℓ : Fin j, C ℓ) // Z.card ≤ k})
        (g : PartialHom (CosetLang (Equiv.Perm (Fin d)) r) (B := Σ ℓ : Fin j, C ℓ)
          (A := Equiv.Perm (Fin d)) X.1),
        (¬ ∃ f : PartialHom (CosetLang (Equiv.Perm (Fin d)) r) (B := C i) (A := Equiv.Perm (Fin d))
          (isoORProjColors i X.1),
          isoORLiftPartialHom hj B₀ B₁ d r hd2 hr har hsz hdC i X.1 f = g) → Ψ ⟨X, g⟩ = 0) := by
  let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (C i) :=
    isoCosetSystem (B₀ i) (B₁ i) d r hd2 (by omega)
      (hasColorClassSizeLe_entry_of_isoOR hj B₀ B₁ hsz hdC i)
  let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (Σ ℓ : Fin j, C ℓ) :=
    isoCosetSystem (isoORStruct B₀ B₁ 0) (isoORStruct B₀ B₁ 1) d r hd2 (by omega) hdC
  let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (Equiv.Perm (Fin d)) :=
    cosetTemplate (Equiv.Perm (Fin d)) r
  exact ⟨_, lift_p_solution_of_map (isoORProjColors i)
    (fun X hX ↦ (card_isoORProjColors_le i X).trans hX)
    (fun h ↦ isoORProjColors_mono i h) (isoORProjColors_empty i)
    (isoORLiftPartialHom hj B₀ B₁ d r hd2 hr har hsz hdC i)
    (isoORLiftPartialHom_injective hj B₀ B₁ d r hd2 hr har hsz hdC i)
    (fun h f ↦ isoORLiftPartialHom_restrict hj B₀ B₁ d r hd2 hr har hsz hdC i h f) hΦ⟩

/-- **Lemma 6.10 (`lem:or-construction-k-consistency`)**: If `f ∈ κ_k(X|_i)` survives
`k`-consistency on `BI(B₀ i; B₁ i)`, then its image `isoORLiftPartialHom i X f` survives
`k`-consistency on `BI(C^0; C^1)`. -/
theorem lem_or_construction_k_consistency {L : Language.{0, 0}} [L.IsRelational]
    [IsEmpty (L.Relations 0)] {j : ℕ} (hj : 1 ≤ j) {C : Fin j → Type}
    (B₀ B₁ : ∀ ℓ : Fin j, ColoredStruct L (C ℓ))
    [∀ ℓ, Finite (B₀ ℓ).carrier] [∀ ℓ, Finite (B₁ ℓ).carrier]
    (d r k : ℕ) (hd2 : 2 ≤ d) (hr : 2 ≤ r) (har : ∀ n, r < n → IsEmpty (L.Relations n))
    (hsz : ∀ ℓ, SameColorSizes (B₀ ℓ) (B₁ ℓ))
    (hdC : HasColorClassSizeLe (isoORStruct B₀ B₁ 0) d) (i : Fin j)
    (X : {Z : Finset (Σ ℓ : Fin j, C ℓ) // Z.card ≤ k})
    (f : let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (C i) :=
          isoCosetSystem (B₀ i) (B₁ i) d r hd2 (by omega)
            (hasColorClassSizeLe_entry_of_isoOR hj B₀ B₁ hsz hdC i)
      let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (Equiv.Perm (Fin d)) :=
          cosetTemplate (Equiv.Perm (Fin d)) r
      PartialHom (CosetLang (Equiv.Perm (Fin d)) r) (B := C i) (A := Equiv.Perm (Fin d))
        (isoORProjColors i X.1))
    (hf : let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (C i) :=
          isoCosetSystem (B₀ i) (B₁ i) d r hd2 (by omega)
            (hasColorClassSizeLe_entry_of_isoOR hj B₀ B₁ hsz hdC i)
      let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (Equiv.Perm (Fin d)) :=
          cosetTemplate (Equiv.Perm (Fin d)) r
      f ∈ kConsistency (CosetLang (Equiv.Perm (Fin d)) r) (C i) (Equiv.Perm (Fin d)) k
        ⟨isoORProjColors i X.1, (card_isoORProjColors_le i X.1).trans X.2⟩) :
    let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (Σ ℓ : Fin j, C ℓ) :=
      isoCosetSystem (isoORStruct B₀ B₁ 0) (isoORStruct B₀ B₁ 1) d r hd2 (by omega) hdC
    let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (Equiv.Perm (Fin d)) :=
      cosetTemplate (Equiv.Perm (Fin d)) r
    isoORLiftPartialHom hj B₀ B₁ d r hd2 hr har hsz hdC i X.1 f ∈
      kConsistency (CosetLang (Equiv.Perm (Fin d)) r) (Σ ℓ : Fin j, C ℓ) (Equiv.Perm (Fin d)) k
        X :=
  let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (C i) :=
    isoCosetSystem (B₀ i) (B₁ i) d r hd2 (by omega)
      (hasColorClassSizeLe_entry_of_isoOR hj B₀ B₁ hsz hdC i)
  let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (Σ ℓ : Fin j, C ℓ) :=
    isoCosetSystem (isoORStruct B₀ B₁ 0) (isoORStruct B₀ B₁ 1) d r hd2 (by omega) hdC
  let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (Equiv.Perm (Fin d)) :=
    cosetTemplate (Equiv.Perm (Fin d)) r
  lift_k_consistency_of_map (isoORProjColors i)
    (fun X hX ↦ (card_isoORProjColors_le i X).trans hX)
    (fun h ↦ isoORProjColors_mono i h)
    (isoORLiftPartialHom hj B₀ B₁ d r hd2 hr har hsz hdC i)
    (fun h g ↦ isoORLiftPartialHom_restrict hj B₀ B₁ d r hd2 hr har hsz hdC i h g) X f hf

end Papers.arxiv_2407_09097
