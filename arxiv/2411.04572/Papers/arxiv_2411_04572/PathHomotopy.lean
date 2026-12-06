module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Chaplin, Heather A. Harrington,
   Ulrike Tillmann, "A notion of homotopy for directed graphs and their flag complexes",
   arXiv:2411.04572 (v1), https://arxiv.org/abs/2411.04572v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Homology.Homotopy
public import Papers.arxiv_2411_04572.ChainComplexes
public import Papers.arxiv_2411_04572.OSCHomotopy

/-!
# Chain Homotopies and Homotopy Invariance of Path Homology

Cylinder lifting map `𝔏`, non-regular and regular boundary product rules, explicit one-step and
multi-step zig-zag chain homotopies on `Ω(P)`, relative vanishing on fixed vertex subsets, and
homotopy invariance of regular, regularized, and pull-back path homology under standard Lean
axioms.

## Main declarations

- `pathLift`, `regProj_comp_pathLift`, `nonRegBoundary_pathLift_succ`,
  `regBoundary_pathLift_succ`, `omegaLift`: cylinder lifting map `𝔏` and boundary product rules.
- `oneStepChainHomotopyOp`, `oneStepChainHomotopy`, `WkRPCZigZag`, `WkRPCZigZag.chainHomotopyOp`,
  `WkRPCZigZag.chainHomotopy`: explicit chain homotopies and relative vanishing.
- `sysWkRPC_homotopic_nonempty_homotopy`, `pathHomologyFunctor_map_eq_of_homotopic`,
  `pathHomologyFunctor_iso_of_objHomotopyEquiv`: homotopy invariance on `WkRPC`.
- `wkRegularizeFunctor_homotopic`, `pullback_sysWkPathC_homology_map_eq`,
  `pullback_sysWkRPC_homology_map_eq`: regularization compatibility and pull-back invariance.

## Source correspondence

- `arXiv:2411.04572v1`, Section 4.1 (lines 826–952) and relative chain-homotopy vanishing
  supporting Appendix B.2.
-/

public section

namespace Papers.arxiv_2411_04572

open CategoryTheory

universe u v w u₁ v₁

private lemma finsupp_lhom_ext_one (𝔽 : Type v) [Field 𝔽] {α M : Type*}
    [AddCommGroup M] [Module 𝔽 M] {f g : (α →₀ 𝔽) →ₗ[𝔽] M}
    (h : ∀ a : α, f (Finsupp.single a 1) = g (Finsupp.single a 1)) : f = g :=
  Finsupp.lhom_ext' fun a ↦ LinearMap.ext_ring (h a)
private lemma fin_succAbove_val {n : ℕ} (m : Fin (n + 1)) (j : Fin n) :
    (m.succAbove j).1 = if j.1 < m.1 then j.1 else j.1 + 1 := by
  by_cases h : j.1 < m.1
  · rw [Fin.succAbove_of_castSucc_lt m j h, Fin.val_castSucc]; simp [h]
  · rw [Fin.succAbove_of_le_castSucc m j (Nat.le_of_not_lt h), Fin.val_succ]; simp [h]
private lemma sum_fin_sub {M : Type*} [AddCommGroup M] :
    ∀ (m : ℕ) (φ : Fin (m + 1) → M),
      (∑ i : Fin m, (φ i.succ - φ i.castSucc)) = φ (Fin.last m) - φ 0
  | 0, φ => by simp [Fin.last]
  | m + 1, φ => by
      rw [Fin.sum_univ_castSucc]; simp_rw [← Fin.castSucc_succ]
      rw [sum_fin_sub m (fun j ↦ φ j.castSucc), Fin.succ_last, Fin.castSucc_zero]; abel

/-! ### Cylinder lifting map `𝔏` -/

/-- Cylinder lifting map `𝔏 : Λ_k(V) →ₗ[𝔽] Λ_{k+1}(V × Fin 2)` sending each elementary `k`-path
`p = v₀ … vₖ` to `∑_{i=0}^k (-1)^i • (v₀, 0) … (vᵢ, 0)(vᵢ, 1) … (vₖ, 1)`. -/
@[expose] noncomputable def pathLift (𝔽 : Type v) [Field 𝔽] (V : Type u) (k : ℕ) :
    (ElementaryPath V k →₀ 𝔽) →ₗ[𝔽] (ElementaryPath (V × Fin 2) (k + 1) →₀ 𝔽) :=
  Finsupp.lsum 𝔽 fun p : ElementaryPath V k ↦
    ∑ i : Fin (k + 1), (-1 : 𝔽) ^ (i : ℕ) • Finsupp.lsingle (p.cylStep i)

section PathLift
variable (𝔽 : Type v) [Field 𝔽] {V : Type u}

@[simp] lemma pathLift_single_one {k : ℕ} (p : ElementaryPath V k) :
    pathLift 𝔽 V k (Finsupp.single p 1) =
      ∑ i : Fin (k + 1), (-1 : 𝔽) ^ (i : ℕ) • Finsupp.single (p.cylStep i) 1 := by
  simp [pathLift]
lemma pathLift_single {k : ℕ} (p : ElementaryPath V k) (a : 𝔽) :
    pathLift 𝔽 V k (Finsupp.single p a) =
      a • ∑ i : Fin (k + 1), (-1 : 𝔽) ^ (i : ℕ) • Finsupp.single (p.cylStep i) 1 := by
  rw [← Finsupp.smul_single_one p a, map_smul, pathLift_single_one]
private lemma pathLift_mem_supported {k : ℕ} {S : Set (ElementaryPath V k)}
    {T : Set (ElementaryPath (V × Fin 2) (k + 1))}
    (hST : ∀ p ∈ S, ∀ i : Fin (k + 1), p.cylStep i ∈ T)
    {x : ElementaryPath V k →₀ 𝔽} (hx : x ∈ Finsupp.supported 𝔽 𝔽 S) :
    pathLift 𝔽 V k x ∈ Finsupp.supported 𝔽 𝔽 T := by
  rw [Finsupp.supported_eq_span_single] at hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul a _ _ hy => rw [map_smul]; exact Submodule.smul_mem _ a hy
  | mem _ hy =>
    rcases hy with ⟨p, hp, rfl⟩; rw [pathLift_single_one]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Finsupp.single_mem_supported 𝔽 1 (hST p hp i))

/-- `pathLift` maps regular chains `ℛ_k(V)` into `ℛ_{k+1}(V × Fin 2)`. -/
theorem pathLift_mem_regPathSubmodule {k : ℕ} {x : ElementaryPath V k →₀ 𝔽}
    (hx : x ∈ regPathSubmodule 𝔽 V k) :
    pathLift 𝔽 V k x ∈ regPathSubmodule 𝔽 (V × Fin 2) (k + 1) :=
  pathLift_mem_supported 𝔽 (fun _ hp _ ↦ ElementaryPath.isRegular_cylStep_iff.mpr hp) hx
/-- `pathLift` maps irregular chains `ℐ_k(V)` into `ℐ_{k+1}(V × Fin 2)`. -/
theorem pathLift_mem_irregPathSubmodule {k : ℕ} {x : ElementaryPath V k →₀ 𝔽}
    (hx : x ∈ irregPathSubmodule 𝔽 V k) :
    pathLift 𝔽 V k x ∈ irregPathSubmodule 𝔽 (V × Fin 2) (k + 1) :=
  pathLift_mem_supported 𝔽 (fun _ hp _ ↦ ElementaryPath.isIrregular_cylStep_iff.mpr hp) hx
/-- Regular projection commutes with the cylinder lifting map `pathLift`. -/
@[simp] theorem regProj_comp_pathLift (V : Type u) (k : ℕ) :
    (regProj 𝔽 (V × Fin 2) (k + 1)).comp (pathLift 𝔽 V k) =
      (pathLift 𝔽 V k).comp (regProj 𝔽 V k) := by
  refine finsupp_lhom_ext_one 𝔽 fun p ↦ ?_
  by_cases hp : p.IsRegular
  · simp only [LinearMap.comp_apply, regProj_single_of_isRegular 𝔽 hp]
    exact regProj_eq_self_of_mem 𝔽
      (pathLift_mem_regPathSubmodule 𝔽 (single_mem_regPathSubmodule 𝔽 hp 1))
  · have hpi := ElementaryPath.not_isRegular_iff_isIrregular.mp hp
    simp only [LinearMap.comp_apply, regProj_single_of_isIrregular 𝔽 hpi, map_zero]
    exact regProj_eq_zero_of_mem 𝔽
      (pathLift_mem_irregPathSubmodule 𝔽 (single_mem_irregPathSubmodule 𝔽 hpi 1))
/-- `pathLift` maps allowed `k`-chains `C_k(P)` into `C_{k+1}(Cyl(P))`. -/
theorem pathLift_mem_allowedSubmodule {P : PathComplex V} {k : ℕ}
    {x : ElementaryPath V k →₀ 𝔽} (hx : x ∈ allowedSubmodule 𝔽 P k) :
    pathLift 𝔽 V k x ∈ allowedSubmodule 𝔽 P.cylinder (k + 1) :=
  pathLift_mem_supported 𝔽 (fun _ hp i ↦ PathComplex.cylStep_mem_cylinder hp i) hx

/-! ### Non-regular and regular boundary product rules -/

private lemma deleteVertex_cylStep_succ_of_le {k : ℕ} (p : ElementaryPath V (k + 1))
    {m : Fin (k + 2)} {r : Fin (k + 1)} (hmr : m.1 ≤ r.1) :
    (p.cylStep r.succ).deleteVertex m.castSucc = (p.deleteVertex m).cylStep r := by
  ext t
  · dsimp only [ElementaryPath.deleteVertex_apply, ElementaryPath.cylStep_apply]
    refine congrArg p (Fin.ext ?_)
    simp only [fin_succAbove_val, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega
  · simp only [ElementaryPath.deleteVertex_apply, ElementaryPath.cylStep_apply,
      fin_succAbove_val, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | rfl | omega
private lemma deleteVertex_cylStep_castSucc_of_lt {k : ℕ} (p : ElementaryPath V (k + 1))
    {m : Fin (k + 2)} {r : Fin (k + 1)} (hrm : r.1 < m.1) :
    (p.cylStep r.castSucc).deleteVertex m.succ = (p.deleteVertex m).cylStep r := by
  ext t
  · dsimp only [ElementaryPath.deleteVertex_apply, ElementaryPath.cylStep_apply]
    refine congrArg p (Fin.ext ?_)
    simp only [fin_succAbove_val, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega
  · simp only [ElementaryPath.deleteVertex_apply, ElementaryPath.cylStep_apply,
      fin_succAbove_val, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | rfl | omega

/-- Degree-`0` non-regular boundary product rule `∂^{nreg}_1(𝔏 c) = (ι₁)_* c - (ι₀)_* c`. -/
theorem nonRegBoundary_pathLift_zero (V : Type u) (c : ElementaryPath V 0 →₀ 𝔽) :
    nonRegBoundary 𝔽 (V × Fin 2) 0 (pathLift 𝔽 V 0 c) =
      Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map cylIn₁) c -
        Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map cylIn₀) c := by
  refine LinearMap.congr_fun (finsupp_lhom_ext_one 𝔽
    (f := (nonRegBoundary 𝔽 (V × Fin 2) 0).comp (pathLift 𝔽 V 0))
    (g := Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map cylIn₁) -
      Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map cylIn₀)) fun p ↦ ?_) c
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, pathLift_single_one,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [Fin.sum_univ_one]; simp only [Fin.val_zero, pow_zero, one_smul, nonRegBoundary_single_one]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul]
  rw [show (p.cylStep 0).deleteVertex 0 = p.map cylIn₁ from
      ElementaryPath.dropFirst_cylStep_zero p,
    show (p.cylStep 0).deleteVertex 1 = p.map cylIn₀ from
      ElementaryPath.dropLast_cylStep_last p, sub_eq_add_neg]

/-- Positive-degree non-regular boundary product rule
`∂^{nreg}_{k+2}(𝔏 c) + 𝔏(∂^{nreg}_{k+1} c) = (ι₁)_* c - (ι₀)_* c`. -/
theorem nonRegBoundary_pathLift_succ (V : Type u) (k : ℕ) (c : ElementaryPath V (k + 1) →₀ 𝔽) :
    nonRegBoundary 𝔽 (V × Fin 2) (k + 1) (pathLift 𝔽 V (k + 1) c) +
        pathLift 𝔽 V k (nonRegBoundary 𝔽 V k c) =
      Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map cylIn₁) c -
        Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map cylIn₀) c := by
  refine LinearMap.congr_fun (finsupp_lhom_ext_one 𝔽
    (f := (nonRegBoundary 𝔽 (V × Fin 2) (k + 1)).comp (pathLift 𝔽 V (k + 1)) +
      (pathLift 𝔽 V k).comp (nonRegBoundary 𝔽 V k))
    (g := Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map cylIn₁) -
      Finsupp.lmapDomain 𝔽 𝔽 (ElementaryPath.map cylIn₀)) fun p ↦ ?_) c
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, pathLift_single_one,
    nonRegBoundary_single_one, map_sum, map_smul, Finset.smul_sum, smul_smul, ← pow_add,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  let term₁ : Fin (k + 2) × Fin (k + 3) → (ElementaryPath (V × Fin 2) (k + 1) →₀ 𝔽) := fun x ↦
    (-1 : 𝔽) ^ (x.1.1 + x.2.1) • Finsupp.single ((p.cylStep x.1).deleteVertex x.2) 1
  let term₂ : Fin (k + 2) × Fin (k + 1) → (ElementaryPath (V × Fin 2) (k + 1) →₀ 𝔽) := fun y ↦
    (-1 : 𝔽) ^ (y.1.1 + y.2.1) • Finsupp.single ((p.deleteVertex y.1).cylStep y.2) 1
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  change (∑ x : Fin (k + 2) × Fin (k + 3), term₁ x) +
      (∑ y : Fin (k + 2) × Fin (k + 1), term₂ y) =
    Finsupp.single (p.map cylIn₁) 1 - Finsupp.single (p.map cylIn₀) 1
  let diag : Fin (k + 2) × Fin (k + 3) → Prop := fun x ↦ x.2 = x.1.castSucc ∨ x.2 = x.1.succ
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := diag)]
  have hoff : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ diag x), term₁ x =
      -∑ y ∈ (Finset.univ : Finset (Fin (k + 2) × Fin (k + 1))), term₂ y := by
    rw [← Finset.sum_neg_distrib]; symm
    refine Finset.sum_bij
      (fun y _ ↦ if y.1.1 ≤ y.2.1 then (y.2.succ, y.1.castSucc) else (y.2.castSucc, y.1.succ))
      (fun y _ ↦ ?_) (fun y₁ _ y₂ _ h ↦ ?_) (fun x hx ↦ ?_) (fun y _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, diag, not_or, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_succ]; split_ifs <;> dsimp <;> omega
    · by_cases h₁ : y₁.1.1 ≤ y₁.2.1 <;> by_cases h₂ : y₂.1.1 ≤ y₂.2.1 <;>
        simp only [h₁, h₂, ↓reduceIte, Prod.mk.injEq, Fin.succ_inj, Fin.castSucc_inj] at h
      · exact Prod.ext h.2 h.1
      · have ha := congrArg Fin.val h.1; have hb := congrArg Fin.val h.2
        simp only [Fin.val_succ, Fin.val_castSucc] at ha hb; omega
      · have ha := congrArg Fin.val h.1; have hb := congrArg Fin.val h.2
        simp only [Fin.val_succ, Fin.val_castSucc] at ha hb; omega
      · exact Prod.ext h.2 h.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, diag, not_or, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_succ] at hx
      by_cases hlt : x.2.1 < x.1.1
      · refine ⟨(⟨x.2.1, by omega⟩, ⟨x.1.1 - 1, by omega⟩), Finset.mem_univ _, ?_⟩
        rw [ite_eq_left (by dsimp; omega)]
        exact Prod.ext (Fin.ext (by simp only [Fin.val_succ]; omega)) (Fin.ext rfl)
      · refine ⟨(⟨x.2.1 - 1, by omega⟩, ⟨x.1.1, by omega⟩), Finset.mem_univ _, ?_⟩
        rw [ite_eq_right (by dsimp; omega)]
        exact Prod.ext (Fin.ext rfl) (Fin.ext (by simp only [Fin.val_succ]; omega))
    · by_cases hy : y.1.1 ≤ y.2.1
      · rw [ite_eq_left hy]; simp only [term₁, term₂, Fin.val_succ, Fin.val_castSucc,
          deleteVertex_cylStep_succ_of_le p hy, ← neg_smul]
        congr 1; rw [show y.2.1 + 1 + y.1.1 = (y.1.1 + y.2.1) + 1 by omega, pow_succ]; ring
      · rw [ite_eq_right hy]; simp only [term₁, term₂, Fin.val_succ, Fin.val_castSucc,
          deleteVertex_cylStep_castSucc_of_lt p (Nat.lt_of_not_ge hy), ← neg_smul]
        congr 1; rw [show y.2.1 + (y.1.1 + 1) = (y.1.1 + y.2.1) + 1 by omega, pow_succ]; ring
  have hdiag : ∑ x ∈ Finset.univ.filter diag, term₁ x =
      Finsupp.single (p.map cylIn₁) 1 - Finsupp.single (p.map cylIn₀) 1 := by
    have hprod : (Finset.univ.filter diag : Finset (Fin (k + 2) × Fin (k + 3))) =
        Finset.univ.biUnion fun i : Fin (k + 2) ↦ {(i, i.castSucc), (i, i.succ)} := by
      ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, diag]
      exact ⟨fun | .inl h => ⟨i, .inl ⟨rfl, h⟩⟩ | .inr h => ⟨i, .inr ⟨rfl, h⟩⟩,
        fun ⟨_, h⟩ ↦ h.elim (fun ⟨h₁, h₂⟩ ↦ .inl (h₁ ▸ h₂)) (fun ⟨h₁, h₂⟩ ↦ .inr (h₁ ▸ h₂))⟩
    rw [hprod, Finset.sum_biUnion (fun i _ i' _ hii' ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> exact hii' (congrArg Prod.fst h))]
    have hpair : ∀ i : Fin (k + 2), ∑ x ∈ ({(i, i.castSucc), (i, i.succ)} :
        Finset (Fin (k + 2) × Fin (k + 3))), term₁ x =
        Finsupp.single ((p.cylStep i).deleteVertex i.castSucc) 1 -
          Finsupp.single ((p.cylStep i).deleteVertex i.succ) 1 := fun i ↦ by
      rw [Finset.sum_pair (fun h ↦ by have := congrArg (fun q ↦ q.2.1) h; dsimp at this; omega)]
      have heven : (-1 : 𝔽) ^ (i.1 + i.1) = 1 := by rw [← two_mul, pow_mul, neg_one_sq, one_pow]
      have hodd : (-1 : 𝔽) ^ (i.1 + (i.1 + 1)) = -1 := by
        rw [show i.1 + (i.1 + 1) = (i.1 + i.1) + 1 by omega, pow_succ, heven, one_mul]
      simp only [term₁, Fin.val_castSucc, Fin.val_succ, heven, hodd, one_smul, neg_one_smul,
        sub_eq_add_neg]
    simp_rw [hpair, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_succ (fun i : Fin (k + 2) ↦
        Finsupp.single ((p.cylStep i).deleteVertex i.castSucc) (1 : 𝔽)),
      Fin.sum_univ_castSucc (fun i : Fin (k + 2) ↦
        Finsupp.single ((p.cylStep i).deleteVertex i.succ) (1 : 𝔽))]
    simp_rw [← ElementaryPath.cylJump_eq_deleteVertex_cylStep_succ,
      ← ElementaryPath.cylJump_eq_deleteVertex_cylStep_castSucc]
    rw [show (p.cylStep 0).deleteVertex ((0 : Fin (k + 2)).castSucc) = p.map cylIn₁ from
        ElementaryPath.dropFirst_cylStep_zero p, Fin.succ_last,
      show (p.cylStep (Fin.last (k + 1))).deleteVertex (Fin.last (k + 2)) = p.map cylIn₀ from
        ElementaryPath.dropLast_cylStep_last p]; abel
  rw [hoff, hdiag]; abel

/-- Degree-`0` regular boundary product rule `∂_1 (𝔏 c) = (ι₁)_* c - (ι₀)_* c`. -/
theorem regBoundary_pathLift_zero (V : Type u) (c : ElementaryPath V 0 →₀ 𝔽) :
    regBoundary 𝔽 (V × Fin 2) 0 (pathLift 𝔽 V 0 c) =
      regPushforward 𝔽 cylIn₁ 0 c - regPushforward 𝔽 cylIn₀ 0 c := by
  rw [regBoundary_apply, nonRegBoundary_pathLift_zero, map_sub]; rfl
/-- Positive-degree regular boundary product rule
`∂_{k+2}(𝔏 c) + 𝔏(∂_{k+1} c) = (ι₁)_* c - (ι₀)_* c`. -/
theorem regBoundary_pathLift_succ (V : Type u) (k : ℕ) (c : ElementaryPath V (k + 1) →₀ 𝔽) :
    regBoundary 𝔽 (V × Fin 2) (k + 1) (pathLift 𝔽 V (k + 1) c) +
        pathLift 𝔽 V k (regBoundary 𝔽 V k c) =
      regPushforward 𝔽 cylIn₁ (k + 1) c - regPushforward 𝔽 cylIn₀ (k + 1) c := by
  have h := congrArg (regProj 𝔽 (V × Fin 2) (k + 1)) (nonRegBoundary_pathLift_succ 𝔽 V k c)
  rw [map_add, map_sub] at h
  have hcomm := LinearMap.congr_fun (regProj_comp_pathLift 𝔽 V k) (nonRegBoundary 𝔽 V k c)
  simp only [LinearMap.comp_apply] at hcomm; rw [hcomm] at h; exact h
/-- `pathLift` maps `Ω_k(P)` into `Ω_{k+1}(Cyl(P))` for every path complex `P`. -/
theorem pathLift_mem_omegaSubmodule (P : PathComplex V) {k : ℕ}
    {c : ElementaryPath V k →₀ 𝔽} (hc : c ∈ omegaSubmodule 𝔽 P k) :
    pathLift 𝔽 V k c ∈ omegaSubmodule 𝔽 P.cylinder (k + 1) := by
  have h0w := (isStrongPathMorphism_cylIn₀ P).isWeakPathMorphism
  have h1w := (isStrongPathMorphism_cylIn₁ P).isWeakPathMorphism
  cases k with
  | zero =>
    refine ⟨pathLift_mem_allowedSubmodule 𝔽 hc, ?_⟩
    change regBoundary 𝔽 (V × Fin 2) 0 (pathLift 𝔽 V 0 c) ∈ allowedSubmodule 𝔽 P.cylinder 0
    rw [regBoundary_pathLift_zero]
    exact Submodule.sub_mem _ (regPushforward_mem_allowedSubmodule 𝔽 h1w hc)
      (regPushforward_mem_allowedSubmodule 𝔽 h0w hc)
  | succ m =>
    refine ⟨pathLift_mem_allowedSubmodule 𝔽 hc.1, ?_⟩
    change regBoundary 𝔽 (V × Fin 2) (m + 1) (pathLift 𝔽 V (m + 1) c) ∈
      allowedSubmodule 𝔽 P.cylinder (m + 1)
    rw [eq_sub_of_add_eq (regBoundary_pathLift_succ 𝔽 V m c)]
    exact Submodule.sub_mem _
      (Submodule.sub_mem _ (regPushforward_mem_allowedSubmodule 𝔽 h1w hc.1)
        (regPushforward_mem_allowedSubmodule 𝔽 h0w hc.1))
      (pathLift_mem_allowedSubmodule 𝔽 hc.2)
/-- Restriction of the cylinder lifting map `𝔏` to `Ω_k(P) →ₗ[𝔽] Ω_{k+1}(Cyl(P))`. -/
@[expose] noncomputable def omegaLift (P : PathComplex V) (k : ℕ) :
    omegaSubmodule 𝔽 P k →ₗ[𝔽] omegaSubmodule 𝔽 P.cylinder (k + 1) :=
  LinearMap.restrict (pathLift 𝔽 V k) fun _ hc ↦ pathLift_mem_omegaSubmodule 𝔽 P hc
@[simp, grind =] lemma coe_omegaLift_apply (P : PathComplex V) (k : ℕ)
    (c : omegaSubmodule 𝔽 P k) :
    (omegaLift 𝔽 P k c : ElementaryPath (V × Fin 2) (k + 1) →₀ 𝔽) = pathLift 𝔽 V k c.1 := rfl
/-- Degree-`0` boundary product rule on `Ω_0(P)`: `∂_1 (𝔏 c) = (ι₁)_* c - (ι₀)_* c`. -/
theorem omegaBoundary_omegaLift_zero (P : PathComplex V) (c : omegaSubmodule 𝔽 P 0) :
    omegaBoundary 𝔽 P.cylinder 0 (omegaLift 𝔽 P 0 c) =
      omegaComponentMap 𝔽 (isStrongPathMorphism_cylIn₁ P).isWeakPathMorphism 0 c -
        omegaComponentMap 𝔽 (isStrongPathMorphism_cylIn₀ P).isWeakPathMorphism 0 c := by
  let _ := P.paths; exact Subtype.ext (regBoundary_pathLift_zero 𝔽 V c.1)
/-- Positive-degree boundary product rule on `Ω_{k+1}(P)`:
`∂_{k+2}(𝔏 c) + 𝔏(∂_{k+1} c) = (ι₁)_* c - (ι₀)_* c`. -/
theorem omegaBoundary_omegaLift_succ (P : PathComplex V) (k : ℕ)
    (c : omegaSubmodule 𝔽 P (k + 1)) :
    omegaBoundary 𝔽 P.cylinder (k + 1) (omegaLift 𝔽 P (k + 1) c) +
        omegaLift 𝔽 P k (omegaBoundary 𝔽 P k c) =
      omegaComponentMap 𝔽 (isStrongPathMorphism_cylIn₁ P).isWeakPathMorphism (k + 1) c -
        omegaComponentMap 𝔽 (isStrongPathMorphism_cylIn₀ P).isWeakPathMorphism (k + 1) c := by
  let _ := P.paths; exact Subtype.ext (regBoundary_pathLift_succ 𝔽 V k c.1)
end PathLift

/-! ### Explicit one-step chain homotopy and relative vanishing -/

/-- Degree-`k` component `L_k = F_* ∘ 𝔏 : Ω_k(P₁) →ₗ[𝔽] Ω_{k+1}(P₂)` of the chain homotopy
associated to a weak path morphism `F : Cyl(P₁) → P₂`. -/
@[expose] noncomputable def oneStepChainHomotopyOp (𝔽 : Type v) [Field 𝔽]
    {V₁ : Type u} {V₂ : Type w}
    {P₁ : PathComplex V₁} {P₂ : PathComplex V₂} {F : V₁ × Fin 2 → V₂}
    (hF : IsWeakPathMorphism P₁.cylinder P₂ F) (k : ℕ) :
    omegaSubmodule 𝔽 P₁ k →ₗ[𝔽] omegaSubmodule 𝔽 P₂ (k + 1) :=
  (omegaComponentMap 𝔽 hF (k + 1)).comp (omegaLift 𝔽 P₁ k)

section OneStepHomotopy
variable (𝔽 : Type v) [Field 𝔽]

section CrossUniverse
variable {V₁ : Type u} {V₂ : Type w} {P₁ : PathComplex V₁} {P₂ : PathComplex V₂}

@[simp, grind =] lemma coe_oneStepChainHomotopyOp_apply {F : V₁ × Fin 2 → V₂}
    (hF : IsWeakPathMorphism P₁.cylinder P₂ F) (k : ℕ) (c : omegaSubmodule 𝔽 P₁ k) :
    (oneStepChainHomotopyOp 𝔽 hF k c : ElementaryPath V₂ (k + 1) →₀ 𝔽) =
      regPushforward 𝔽 F (k + 1) (pathLift 𝔽 V₁ k c.1) := rfl
/-- Degree-`0` chain-homotopy identity `∂_1 (L_0 c) = g_* c - f_* c`. -/
theorem omegaBoundary_oneStepChainHomotopyOp_zero {f g : V₁ → V₂} {F : V₁ × Fin 2 → V₂}
    (hf : IsWeakPathMorphism P₁ P₂ f) (hg : IsWeakPathMorphism P₁ P₂ g)
    (hF : IsWeakPathMorphism P₁.cylinder P₂ F)
    (h0 : ∀ v, F (v, 0) = f v) (h1 : ∀ v, F (v, 1) = g v) (c : omegaSubmodule 𝔽 P₁ 0) :
    omegaBoundary 𝔽 P₂ 0 (oneStepChainHomotopyOp 𝔽 hF 0 c) =
      omegaComponentMap 𝔽 hg 0 c - omegaComponentMap 𝔽 hf 0 c := by
  have hb := LinearMap.congr_fun (omegaBoundary_comp_omegaComponentMap 𝔽 hF 0)
    (omegaLift 𝔽 P₁ 0 c)
  have hc1 := LinearMap.congr_fun
    (omegaComponentMap_comp 𝔽 hF (isStrongPathMorphism_cylIn₁ P₁).isWeakPathMorphism 0) c
  have hc0 := LinearMap.congr_fun
    (omegaComponentMap_comp 𝔽 hF (isStrongPathMorphism_cylIn₀ P₁).isWeakPathMorphism 0) c
  simp only [LinearMap.comp_apply] at hb hc1 hc0
  rw [oneStepChainHomotopyOp, LinearMap.comp_apply, hb, omegaBoundary_omegaLift_zero, map_sub,
    hc1, hc0]; apply Subtype.ext
  simp [show F ∘ cylIn₁ = g from funext h1, show F ∘ cylIn₀ = f from funext h0]
/-- Positive-degree chain-homotopy identity `(∂ L_{k+1} + L_k ∂)(c) = g_* c - f_* c`. -/
theorem omegaBoundary_oneStepChainHomotopyOp_succ {f g : V₁ → V₂} {F : V₁ × Fin 2 → V₂}
    (hf : IsWeakPathMorphism P₁ P₂ f) (hg : IsWeakPathMorphism P₁ P₂ g)
    (hF : IsWeakPathMorphism P₁.cylinder P₂ F)
    (h0 : ∀ v, F (v, 0) = f v) (h1 : ∀ v, F (v, 1) = g v)
    (k : ℕ) (c : omegaSubmodule 𝔽 P₁ (k + 1)) :
    omegaBoundary 𝔽 P₂ (k + 1) (oneStepChainHomotopyOp 𝔽 hF (k + 1) c) +
        oneStepChainHomotopyOp 𝔽 hF k (omegaBoundary 𝔽 P₁ k c) =
      omegaComponentMap 𝔽 hg (k + 1) c - omegaComponentMap 𝔽 hf (k + 1) c := by
  have hb := LinearMap.congr_fun (omegaBoundary_comp_omegaComponentMap 𝔽 hF (k + 1))
    (omegaLift 𝔽 P₁ (k + 1) c)
  have hc1 := LinearMap.congr_fun
    (omegaComponentMap_comp 𝔽 hF (isStrongPathMorphism_cylIn₁ P₁).isWeakPathMorphism (k + 1)) c
  have hc0 := LinearMap.congr_fun
    (omegaComponentMap_comp 𝔽 hF (isStrongPathMorphism_cylIn₀ P₁).isWeakPathMorphism (k + 1)) c
  simp only [LinearMap.comp_apply] at hb hc1 hc0
  rw [oneStepChainHomotopyOp, oneStepChainHomotopyOp, LinearMap.comp_apply, LinearMap.comp_apply,
    hb, ← map_add, omegaBoundary_omegaLift_succ, map_sub, hc1, hc0]; apply Subtype.ext
  simp [show F ∘ cylIn₁ = g from funext h1, show F ∘ cylIn₀ = f from funext h0]
/-- Relative vanishing of `regPushforward F ∘ pathLift` when `F (v, 0) = F (v, 1)` on `A`. -/
theorem regPushforward_pathLift_eq_zero_of_eq_on {F : V₁ × Fin 2 → V₂} {A : Set V₁}
    (hFA : ∀ v ∈ A, F (v, 0) = F (v, 1)) {k : ℕ} {x : ElementaryPath V₁ k →₀ 𝔽}
    (hx : x ∈ Finsupp.supported 𝔽 𝔽 {p : ElementaryPath V₁ k | ∀ i, p i ∈ A}) :
    regPushforward 𝔽 F (k + 1) (pathLift 𝔽 V₁ k x) = 0 := by
  rw [Finsupp.supported_eq_span_single] at hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hy hz => rw [map_add, map_add, hy, hz, add_zero]
  | smul a _ _ hy => rw [map_smul, map_smul, hy, smul_zero]
  | mem _ hy =>
    rcases hy with ⟨p, hpA, rfl⟩; rw [pathLift_single_one, map_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [map_smul, regPushforward_single_of_isIrregular 𝔽 F ?_ 1, smul_zero]
    refine ⟨r.1, r.isLt, ?_⟩
    change F (p.cylStep r r.castSucc) = F (p.cylStep r r.succ)
    rw [ElementaryPath.cylStep_castSucc_self, ElementaryPath.cylStep_succ_self]
    exact hFA (p r) (hpA r)
/-- Relative vanishing of `oneStepChainHomotopyOp` on chains supported on `A`. -/
theorem oneStepChainHomotopyOp_eq_zero_of_eq_on {F : V₁ × Fin 2 → V₂}
    (hF : IsWeakPathMorphism P₁.cylinder P₂ F) {A : Set V₁}
    (hFA : ∀ v ∈ A, F (v, 0) = F (v, 1)) {k : ℕ} (c : omegaSubmodule 𝔽 P₁ k)
    (hc : ∀ p ∈ c.1.support, ∀ i, p i ∈ A) :
    oneStepChainHomotopyOp 𝔽 hF k c = 0 :=
  Subtype.ext <| regPushforward_pathLift_eq_zero_of_eq_on 𝔽 hFA
    ((Finsupp.mem_supported 𝔽 c.1).mpr fun p hp ↦ hc p hp)

private lemma regPushforward_mem_supported_range {V₀ : Type*} (ι : V₀ → V₁)
    (k : ℕ) (x : ElementaryPath V₀ k →₀ 𝔽) :
    regPushforward 𝔽 ι k x ∈
      Finsupp.supported 𝔽 𝔽 {q : ElementaryPath V₁ k | ∀ j, q j ∈ Set.range ι} := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | single q a =>
    by_cases hreg : (q.map ι).IsRegular
    · rw [regPushforward_single_of_isRegular 𝔽 ι hreg]
      exact Finsupp.single_mem_supported 𝔽 a fun j ↦ ⟨q j, rfl⟩
    · rw [regPushforward_single_of_isIrregular 𝔽 ι
        (ElementaryPath.not_isRegular_iff_isIrregular.mp hreg)]
      exact Submodule.zero_mem _

/-- Precomposing `oneStepChainHomotopyOp` with `ι_* : Ω_k(P₀) → Ω_k(P₁)` vanishes whenever
`F (ι u, 0) = F (ι u, 1)` for all `u : V₀`. -/
theorem oneStepChainHomotopyOp_comp_omegaComponentMap_eq_zero {V₀ : Type*} {P₀ : PathComplex V₀}
    {ι : V₀ → V₁} {F : V₁ × Fin 2 → V₂} (hι : IsWeakPathMorphism P₀ P₁ ι)
    (hF : IsWeakPathMorphism P₁.cylinder P₂ F) (hFι : ∀ u : V₀, F (ι u, 0) = F (ι u, 1))
    (k : ℕ) : (oneStepChainHomotopyOp 𝔽 hF k).comp (omegaComponentMap 𝔽 hι k) = 0 := by
  ext c : 1; rw [LinearMap.comp_apply, LinearMap.zero_apply]
  exact oneStepChainHomotopyOp_eq_zero_of_eq_on 𝔽 hF (A := Set.range ι)
    (by rintro _ ⟨u, rfl⟩; exact hFι u) (omegaComponentMap 𝔽 hι k c) fun p hp i ↦
    (Finsupp.mem_supported 𝔽 _).mp (regPushforward_mem_supported_range 𝔽 ι k c.1) hp i
end CrossUniverse

private lemma omegaChainComplex_d_hom {V : Type u} (P : PathComplex V) (k : ℕ) :
    ((omegaChainComplex 𝔽 P).d (k + 1) k).hom = omegaBoundary 𝔽 P k := by
  change (ChainComplex.of.d (fun m ↦ ModuleCat.of 𝔽 (omegaSubmodule 𝔽 P m))
    (fun m ↦ ModuleCat.ofHom (omegaBoundary 𝔽 P m)) (k + 1) k).hom = omegaBoundary 𝔽 P k
  rw [ChainComplex.of_d]; rfl

/-- Construct a chain `Homotopy` between `omegaChainMap 𝔽 hf` and `omegaChainMap 𝔽 hg` from any
degree-`+1` linear operator `L` satisfying `(∂ L + L ∂)(c) = g_* c - f_* c`. -/
noncomputable def omegaChainHomotopyOfOp {V₁ V₂ : Type u} {P₁ : PathComplex V₁}
    {P₂ : PathComplex V₂} {f g : V₁ → V₂} (hf : IsWeakPathMorphism P₁ P₂ f)
    (hg : IsWeakPathMorphism P₁ P₂ g)
    (L : ∀ k : ℕ, omegaSubmodule 𝔽 P₁ k →ₗ[𝔽] omegaSubmodule 𝔽 P₂ (k + 1))
    (h0 : ∀ c, omegaBoundary 𝔽 P₂ 0 (L 0 c) =
      omegaComponentMap 𝔽 hg 0 c - omegaComponentMap 𝔽 hf 0 c)
    (hsucc : ∀ k c, omegaBoundary 𝔽 P₂ (k + 1) (L (k + 1) c) + L k (omegaBoundary 𝔽 P₁ k c) =
      omegaComponentMap 𝔽 hg (k + 1) c - omegaComponentMap 𝔽 hf (k + 1) c) :
    _root_.Homotopy (omegaChainMap 𝔽 hf) (omegaChainMap 𝔽 hg) where
  hom i j := if h : i + 1 = j then
      (ModuleCat.homEquiv (M := (omegaChainComplex 𝔽 P₁).X i)
        (N := (omegaChainComplex 𝔽 P₂).X (i + 1))).symm (-L i) ≫
        eqToHom (congrArg (omegaChainComplex 𝔽 P₂).X h) else 0
  zero _ _ w := dite_eq_right w
  comm i := by
    apply ModuleCat.hom_ext
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, zero_add,
        prevD_eq _ (rfl : (ComplexShape.down ℕ).Rel 1 0), dite_eq_left rfl, eqToHom_refl,
        Category.comp_id, ModuleCat.hom_add, ModuleCat.hom_comp, omegaChainComplex_d_hom]
      ext c; change omegaComponentMap 𝔽 hf 0 c =
        omegaBoundary 𝔽 P₂ 0 (-L 0 c) + omegaComponentMap 𝔽 hg 0 c
      rw [map_neg, h0 c]; abel
    | succ k =>
      rw [dNext_eq _ (rfl : (ComplexShape.down ℕ).Rel (k + 1) k),
        prevD_eq _ (rfl : (ComplexShape.down ℕ).Rel (k + 2) (k + 1)),
        dite_eq_left rfl, dite_eq_left rfl, eqToHom_refl, eqToHom_refl, Category.comp_id,
        Category.comp_id, ModuleCat.hom_add, ModuleCat.hom_add, ModuleCat.hom_comp,
        ModuleCat.hom_comp, omegaChainComplex_d_hom, omegaChainComplex_d_hom]
      ext c; change omegaComponentMap 𝔽 hf (k + 1) c =
        (-L k (omegaBoundary 𝔽 P₁ k c) + omegaBoundary 𝔽 P₂ (k + 1) (-L (k + 1) c)) +
          omegaComponentMap 𝔽 hg (k + 1) c
      rw [map_neg, ← neg_add_rev, hsucc k c]; abel
@[simp] lemma hom_omegaChainHomotopyOfOp_succ_hom {V₁ V₂ : Type u} {P₁ : PathComplex V₁}
    {P₂ : PathComplex V₂} {f g : V₁ → V₂} (hf : IsWeakPathMorphism P₁ P₂ f)
    (hg : IsWeakPathMorphism P₁ P₂ g)
    (L : ∀ k : ℕ, omegaSubmodule 𝔽 P₁ k →ₗ[𝔽] omegaSubmodule 𝔽 P₂ (k + 1))
    (h0 : ∀ c, omegaBoundary 𝔽 P₂ 0 (L 0 c) =
      omegaComponentMap 𝔽 hg 0 c - omegaComponentMap 𝔽 hf 0 c)
    (hsucc : ∀ k c, omegaBoundary 𝔽 P₂ (k + 1) (L (k + 1) c) + L k (omegaBoundary 𝔽 P₁ k c) =
      omegaComponentMap 𝔽 hg (k + 1) c - omegaComponentMap 𝔽 hf (k + 1) c) (k : ℕ) :
    ((omegaChainHomotopyOfOp 𝔽 hf hg L h0 hsucc).hom k (k + 1)).hom = -L k := by
  dsimp only [omegaChainHomotopyOfOp]; rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id]; rfl
lemma toFun_zero_of_isOneStep {X Y : WkRPC.{u}} {f g : X ⟶ Y}
    {H : wkRPCCylFunctor.cyl.obj X ⟶ Y} (hH : wkRPCCylFunctor.IsOneStepHomotopy f g H) (v : X.V) :
    H.toFun (v, 0) = f.toFun v := congrFun (congrArg WkRPC.Hom.toFun hH.1) v
lemma toFun_one_of_isOneStep {X Y : WkRPC.{u}} {f g : X ⟶ Y}
    {H : wkRPCCylFunctor.cyl.obj X ⟶ Y} (hH : wkRPCCylFunctor.IsOneStepHomotopy f g H) (v : X.V) :
    H.toFun (v, 1) = g.toFun v := congrFun (congrArg WkRPC.Hom.toFun hH.2) v
/-- Chain homotopy induced by a one-step cylinder homotopy `H : Cyl(X) ⟶ Y` in `WkRPC`. -/
noncomputable def oneStepChainHomotopy {X Y : WkRPC.{u}} {f g : X ⟶ Y}
    {H : wkRPCCylFunctor.cyl.obj X ⟶ Y} (hH : wkRPCCylFunctor.IsOneStepHomotopy f g H) :
    _root_.Homotopy ((omegaFunctor 𝔽).map f) ((omegaFunctor 𝔽).map g) :=
  omegaChainHomotopyOfOp 𝔽 f.isWeakPathMorphism g.isWeakPathMorphism
    (oneStepChainHomotopyOp 𝔽 H.isWeakPathMorphism)
    (omegaBoundary_oneStepChainHomotopyOp_zero 𝔽 f.isWeakPathMorphism g.isWeakPathMorphism
      H.isWeakPathMorphism (toFun_zero_of_isOneStep hH) (toFun_one_of_isOneStep hH))
    (omegaBoundary_oneStepChainHomotopyOp_succ 𝔽 f.isWeakPathMorphism g.isWeakPathMorphism
      H.isWeakPathMorphism (toFun_zero_of_isOneStep hH) (toFun_one_of_isOneStep hH))

/-! ### Explicit multi-step zig-zag chain homotopy and homotopy invariance on `WkRPC` -/

/-- Explicit finite cylinder homotopy zig-zag `f = seq 0, …, seq steps = g` in `WkRPC`. -/
structure WkRPCZigZag {X Y : WkRPC.{u}} (f g : X ⟶ Y) where
  /-- Number of one-step homotopy steps. -/
  steps : ℕ
  /-- Intermediate weak path morphisms `f = seq 0, …, seq steps = g`. -/
  seq : Fin (steps + 1) → (X ⟶ Y)
  /-- Initial endpoint condition `seq 0 = f`. -/
  head_eq : seq 0 = f
  /-- Terminal endpoint condition `seq (Fin.last steps) = g`. -/
  last_eq : seq (Fin.last steps) = g
  /-- Orientation of the `i`-th one-step homotopy (`true` forward, `false` backward). -/
  dir : Fin steps → Bool
  /-- Explicit cylinder morphism `Cyl(X) ⟶ Y` witnessing the `i`-th step. -/
  homotopy : ∀ _ : Fin steps, wkRPCCylFunctor.cyl.obj X ⟶ Y
  /-- Verification that `homotopy i` connects `seq i.castSucc` and `seq i.succ`. -/
  isStep : ∀ i : Fin steps,
    if dir i then wkRPCCylFunctor.IsOneStepHomotopy (seq i.castSucc) (seq i.succ) (homotopy i)
    else wkRPCCylFunctor.IsOneStepHomotopy (seq i.succ) (seq i.castSucc) (homotopy i)
/-- Morphisms in `WkRPC` are `sysWkRPC`-homotopic iff connected by an explicit `WkRPCZigZag`. -/
theorem nonempty_wkRPCZigZag_iff_homotopic {X Y : WkRPC.{u}} {f g : X ⟶ Y} :
    Nonempty (WkRPCZigZag f g) ↔ sysWkRPC.Homotopic f g := by
  rw [OneStepSystem.homotopic_iff_exists_zigZag]
  refine ⟨fun ⟨Z⟩ ↦ ⟨Z.steps, Z.seq, Z.head_eq, Z.last_eq, fun i ↦ ?_⟩,
    fun ⟨m, seq, h0, hm, hs⟩ ↦ ?_⟩
  · have hi := Z.isStep i
    cases hd : Z.dir i <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hi
    · exact .inr ⟨Z.homotopy i, hi⟩
    · exact .inl ⟨Z.homotopy i, hi⟩
  · have hex : ∀ i : Fin m, ∃ (b : Bool) (H : wkRPCCylFunctor.cyl.obj X ⟶ Y),
        if b then wkRPCCylFunctor.IsOneStepHomotopy (seq i.castSucc) (seq i.succ) H
        else wkRPCCylFunctor.IsOneStepHomotopy (seq i.succ) (seq i.castSucc) H := fun i ↦
      (hs i).elim (fun ⟨H, hH⟩ ↦ ⟨true, H, hH⟩) (fun ⟨H, hH⟩ ↦ ⟨false, H, hH⟩)
    choose dir homotopy isStep using hex; exact ⟨⟨m, seq, h0, hm, dir, homotopy, isStep⟩⟩

namespace WkRPCZigZag
variable {X Y : WkRPC.{u}} {f g : X ⟶ Y} (Z : WkRPCZigZag f g)
/-- Orientation sign `α_i ∈ {1, -1}` of the `i`-th step in a `WkRPCZigZag`. -/
def sign (i : Fin Z.steps) : 𝔽 := if Z.dir i then 1 else -1
/-- Degree-`k` chain homotopy operator `L^{(i)}_k` of the `i`-th step in a `WkRPCZigZag`. -/
noncomputable def stepOp (i : Fin Z.steps) (k : ℕ) :
    omegaSubmodule 𝔽 X.complex k →ₗ[𝔽] omegaSubmodule 𝔽 Y.complex (k + 1) :=
  oneStepChainHomotopyOp 𝔽 (Z.homotopy i).isWeakPathMorphism k
/-- Degree-`0` signed step relation `α_i • ∂_1(L^{(i)}_0 c) = (seq_{i+1})_* c - (seq_i)_* c`. -/
theorem sign_smul_stepOp_zero (i : Fin Z.steps) (c : omegaSubmodule 𝔽 X.complex 0) :
    Z.sign 𝔽 i • omegaBoundary 𝔽 Y.complex 0 (Z.stepOp 𝔽 i 0 c) =
      omegaComponentMap 𝔽 (Z.seq i.succ).isWeakPathMorphism 0 c -
        omegaComponentMap 𝔽 (Z.seq i.castSucc).isWeakPathMorphism 0 c := by
  have hi := Z.isStep i
  cases hd : Z.dir i <;> simp only [sign, hd, Bool.false_eq_true, ↓reduceIte] at hi ⊢
  · rw [stepOp, omegaBoundary_oneStepChainHomotopyOp_zero 𝔽 (Z.seq i.succ).isWeakPathMorphism
      (Z.seq i.castSucc).isWeakPathMorphism (Z.homotopy i).isWeakPathMorphism
      (toFun_zero_of_isOneStep hi) (toFun_one_of_isOneStep hi), neg_one_smul]; abel
  · rw [stepOp, omegaBoundary_oneStepChainHomotopyOp_zero 𝔽 (Z.seq i.castSucc).isWeakPathMorphism
      (Z.seq i.succ).isWeakPathMorphism (Z.homotopy i).isWeakPathMorphism
      (toFun_zero_of_isOneStep hi) (toFun_one_of_isOneStep hi), one_smul]
/-- Positive-degree signed step relation for `Z.stepOp`. -/
theorem sign_smul_stepOp_succ (i : Fin Z.steps) (k : ℕ) (c : omegaSubmodule 𝔽 X.complex (k + 1)) :
    Z.sign 𝔽 i • (omegaBoundary 𝔽 Y.complex (k + 1) (Z.stepOp 𝔽 i (k + 1) c) +
        Z.stepOp 𝔽 i k (omegaBoundary 𝔽 X.complex k c)) =
      omegaComponentMap 𝔽 (Z.seq i.succ).isWeakPathMorphism (k + 1) c -
        omegaComponentMap 𝔽 (Z.seq i.castSucc).isWeakPathMorphism (k + 1) c := by
  have hi := Z.isStep i
  cases hd : Z.dir i <;> simp only [sign, hd, Bool.false_eq_true, ↓reduceIte] at hi ⊢
  · rw [stepOp, stepOp, omegaBoundary_oneStepChainHomotopyOp_succ 𝔽
      (Z.seq i.succ).isWeakPathMorphism (Z.seq i.castSucc).isWeakPathMorphism
      (Z.homotopy i).isWeakPathMorphism (toFun_zero_of_isOneStep hi)
      (toFun_one_of_isOneStep hi), neg_one_smul]; abel
  · rw [stepOp, stepOp, omegaBoundary_oneStepChainHomotopyOp_succ 𝔽
      (Z.seq i.castSucc).isWeakPathMorphism (Z.seq i.succ).isWeakPathMorphism
      (Z.homotopy i).isWeakPathMorphism (toFun_zero_of_isOneStep hi)
      (toFun_one_of_isOneStep hi), one_smul]
/-- Multi-step signed sum chain homotopy operator `L_k = ∑_i α_i • L^{(i)}_k`. -/
noncomputable def chainHomotopyOp (k : ℕ) :
    omegaSubmodule 𝔽 X.complex k →ₗ[𝔽] omegaSubmodule 𝔽 Y.complex (k + 1) :=
  ∑ i : Fin Z.steps, Z.sign 𝔽 i • Z.stepOp 𝔽 i k
/-- Degree-`0` chain-homotopy equation `∂_1 (L_0 c) = g_* c - f_* c` for `chainHomotopyOp`. -/
theorem omegaBoundary_chainHomotopyOp_zero (c : omegaSubmodule 𝔽 X.complex 0) :
    omegaBoundary 𝔽 Y.complex 0 (Z.chainHomotopyOp 𝔽 0 c) =
      omegaComponentMap 𝔽 g.isWeakPathMorphism 0 c -
        omegaComponentMap 𝔽 f.isWeakPathMorphism 0 c := by
  simp only [chainHomotopyOp, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    sign_smul_stepOp_zero]
  rw [sum_fin_sub Z.steps (fun j ↦ omegaComponentMap 𝔽 (Z.seq j).isWeakPathMorphism 0 c),
    Z.last_eq, Z.head_eq]
/-- Positive-degree chain-homotopy equation `(∂ L_{k+1} + L_k ∂)(c) = g_* c - f_* c`. -/
theorem omegaBoundary_chainHomotopyOp_succ (k : ℕ) (c : omegaSubmodule 𝔽 X.complex (k + 1)) :
    omegaBoundary 𝔽 Y.complex (k + 1) (Z.chainHomotopyOp 𝔽 (k + 1) c) +
        Z.chainHomotopyOp 𝔽 k (omegaBoundary 𝔽 X.complex k c) =
      omegaComponentMap 𝔽 g.isWeakPathMorphism (k + 1) c -
        omegaComponentMap 𝔽 f.isWeakPathMorphism (k + 1) c := by
  simp only [chainHomotopyOp, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    ← Finset.sum_add_distrib, ← smul_add, sign_smul_stepOp_succ]
  rw [sum_fin_sub Z.steps (fun j ↦ omegaComponentMap 𝔽 (Z.seq j).isWeakPathMorphism (k + 1) c),
    Z.last_eq, Z.head_eq]
/-- Explicit multi-step chain `Homotopy` built from `Z.chainHomotopyOp`. -/
noncomputable def chainHomotopy :
    _root_.Homotopy ((omegaFunctor 𝔽).map f) ((omegaFunctor 𝔽).map g) :=
  omegaChainHomotopyOfOp 𝔽 f.isWeakPathMorphism g.isWeakPathMorphism (Z.chainHomotopyOp 𝔽)
    (Z.omegaBoundary_chainHomotopyOp_zero 𝔽) (Z.omegaBoundary_chainHomotopyOp_succ 𝔽)
private lemma homotopy_eq_on_of_seq_eq_on {A : Set X.V}
    (hA : ∀ i : Fin Z.steps, ∀ v ∈ A, (Z.seq i.castSucc).toFun v = (Z.seq i.succ).toFun v)
    (i : Fin Z.steps) : ∀ v ∈ A, (Z.homotopy i).toFun (v, 0) = (Z.homotopy i).toFun (v, 1) := by
  intro v hv; have hi := Z.isStep i
  cases hd : Z.dir i <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hi
  · exact (toFun_zero_of_isOneStep hi v).trans
      ((hA i v hv).symm.trans (toFun_one_of_isOneStep hi v).symm)
  · exact (toFun_zero_of_isOneStep hi v).trans
      ((hA i v hv).trans (toFun_one_of_isOneStep hi v).symm)
/-- Relative vanishing of `Z.chainHomotopyOp` on chains supported on `A`. -/
theorem chainHomotopyOp_eq_zero_of_seq_eq_on {A : Set X.V}
    (hA : ∀ i : Fin Z.steps, ∀ v ∈ A, (Z.seq i.castSucc).toFun v = (Z.seq i.succ).toFun v)
    {k : ℕ} (c : omegaSubmodule 𝔽 X.complex k) (hc : ∀ p ∈ c.1.support, ∀ j, p j ∈ A) :
    Z.chainHomotopyOp 𝔽 k c = 0 := by
  simp only [chainHomotopyOp, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [stepOp, oneStepChainHomotopyOp_eq_zero_of_eq_on 𝔽 (Z.homotopy i).isWeakPathMorphism
    (Z.homotopy_eq_on_of_seq_eq_on hA i) c hc, smul_zero]
/-- Precomposing `Z.chainHomotopyOp` with `ι_* : Ω_k(P₀) → Ω_k(X)` vanishes when `Z` fixes `ι`. -/
theorem chainHomotopyOp_comp_omegaComponentMap_eq_zero {V₀ : Type*} {P₀ : PathComplex V₀}
    {ι : V₀ → X.V} (hι : IsWeakPathMorphism P₀ X.complex ι)
    (hA : ∀ i : Fin Z.steps, ∀ u : V₀,
      (Z.seq i.castSucc).toFun (ι u) = (Z.seq i.succ).toFun (ι u))
    (k : ℕ) : (Z.chainHomotopyOp 𝔽 k).comp (omegaComponentMap 𝔽 hι k) = 0 := by
  ext c : 1; simp only [LinearMap.comp_apply, LinearMap.zero_apply, chainHomotopyOp,
    LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hzero := LinearMap.congr_fun
    (oneStepChainHomotopyOp_comp_omegaComponentMap_eq_zero 𝔽 hι (Z.homotopy i).isWeakPathMorphism
      (fun u ↦ Z.homotopy_eq_on_of_seq_eq_on (A := Set.range ι)
        (by rintro j _ ⟨w, rfl⟩; exact hA j w) i (ι u) ⟨u, rfl⟩) k) c
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hzero; rw [stepOp, hzero, smul_zero]
/-- Precomposing `(Z.chainHomotopy 𝔽).hom k (k + 1)` with `(omegaFunctor 𝔽).map ι` vanishes for
any morphism `ι : Z₀ ⟶ X` landing in `A` when every step of `Z` agrees on `A`. -/
theorem map_comp_chainHomotopy_hom_eq_zero {Z₀ : WkRPC.{u}} (ι : Z₀ ⟶ X) {A : Set X.V}
    (hιA : ∀ u : Z₀.V, ι.toFun u ∈ A)
    (hA : ∀ i : Fin Z.steps, ∀ v ∈ A, (Z.seq i.castSucc).toFun v = (Z.seq i.succ).toFun v)
    (k : ℕ) : ((omegaFunctor 𝔽).map ι).f k ≫ (Z.chainHomotopy 𝔽).hom k (k + 1) = 0 := by
  have hcomp :
      (-Z.chainHomotopyOp 𝔽 k).comp (omegaComponentMap 𝔽 ι.isWeakPathMorphism k) = 0 := by
    rw [LinearMap.neg_comp, Z.chainHomotopyOp_comp_omegaComponentMap_eq_zero 𝔽
      ι.isWeakPathMorphism (fun i u ↦ hA i (ι.toFun u) (hιA u)) k, neg_zero]
  apply ModuleCat.hom_ext; ext c
  exact (LinearMap.congr_fun (hom_omegaChainHomotopyOfOp_succ_hom 𝔽 f.isWeakPathMorphism
      g.isWeakPathMorphism (Z.chainHomotopyOp 𝔽) (Z.omegaBoundary_chainHomotopyOp_zero 𝔽)
      (Z.omegaBoundary_chainHomotopyOp_succ 𝔽) k)
    (omegaComponentMap 𝔽 ι.isWeakPathMorphism k c)).trans (LinearMap.congr_fun hcomp c)
end WkRPCZigZag

section WkRPCInvariance
variable {X Y : WkRPC.{u}} {f g : X ⟶ Y}

/-- Every pair of `sysWkRPC`-homotopic morphisms in `WkRPC` induces chain-homotopic chain maps. -/
theorem sysWkRPC_homotopic_nonempty_homotopy (h : sysWkRPC.Homotopic f g) :
    Nonempty (_root_.Homotopy ((omegaFunctor 𝔽).map f) ((omegaFunctor 𝔽).map g)) :=
  let ⟨Z⟩ := nonempty_wkRPCZigZag_iff_homotopic.mpr h; ⟨Z.chainHomotopy 𝔽⟩
/-- `sysWkRPC`-homotopic morphisms induce identical maps on degree-`k` path homology. -/
theorem pathHomologyFunctor_map_eq_of_homotopic (h : sysWkRPC.Homotopic f g) (k : ℕ) :
    (pathHomologyFunctor 𝔽 k).map f = (pathHomologyFunctor 𝔽 k).map g :=
  let ⟨ho⟩ := sysWkRPC_homotopic_nonempty_homotopy 𝔽 h; ho.homologyMap_eq k
/-- `sysWkRPC`-homotopic morphisms induce identical maps on graded path homology. -/
theorem gradedPathHomologyFunctor_map_eq_of_homotopic (h : sysWkRPC.Homotopic f g) :
    (gradedPathHomologyFunctor 𝔽).map f = (gradedPathHomologyFunctor 𝔽).map g :=
  GradedObject.hom_ext _ _ fun k ↦ pathHomologyFunctor_map_eq_of_homotopic 𝔽 h k
/-- Every `sysWkRPC` homotopy equivalence induces a chain homotopy equivalence on `Ω`. -/
theorem sysWkRPC_objHomotopyEquiv_nonempty_homotopyEquiv (h : sysWkRPC.ObjHomotopyEquiv X Y) :
    Nonempty (HomotopyEquiv ((omegaFunctor 𝔽).obj X) ((omegaFunctor 𝔽).obj Y)) := by
  obtain ⟨f', g', hfg, hgf⟩ := h
  obtain ⟨h₁⟩ := sysWkRPC_homotopic_nonempty_homotopy 𝔽 hfg
  obtain ⟨h₂⟩ := sysWkRPC_homotopic_nonempty_homotopy 𝔽 hgf
  exact ⟨{ hom := (omegaFunctor 𝔽).map f', inv := (omegaFunctor 𝔽).map g',
           homotopyHomInvId := (Homotopy.ofEq ((omegaFunctor 𝔽).map_comp f' g').symm).trans
             (h₁.trans (Homotopy.ofEq ((omegaFunctor 𝔽).map_id X))),
           homotopyInvHomId := (Homotopy.ofEq ((omegaFunctor 𝔽).map_comp g' f').symm).trans
             (h₂.trans (Homotopy.ofEq ((omegaFunctor 𝔽).map_id Y))) }⟩
/-- `sysWkRPC`-homotopy equivalent objects have isomorphic degree-`k` path homology. -/
theorem pathHomologyFunctor_iso_of_objHomotopyEquiv (h : sysWkRPC.ObjHomotopyEquiv X Y) (k : ℕ) :
    Nonempty (((pathHomologyFunctor 𝔽 k).obj X) ≅ ((pathHomologyFunctor 𝔽 k).obj Y)) :=
  let ⟨e⟩ := sysWkRPC_objHomotopyEquiv_nonempty_homotopyEquiv 𝔽 h; ⟨e.toHomologyIso k⟩
/-- `sysWkRPC`-homotopy equivalent objects have isomorphic graded path homology. -/
theorem gradedPathHomologyFunctor_iso_of_objHomotopyEquiv (h : sysWkRPC.ObjHomotopyEquiv X Y) :
    Nonempty (((gradedPathHomologyFunctor 𝔽).obj X) ≅ ((gradedPathHomologyFunctor 𝔽).obj Y)) :=
  let ⟨e⟩ := sysWkRPC_objHomotopyEquiv_nonempty_homotopyEquiv 𝔽 h
  ⟨GradedObject.isoMk _ _ fun k ↦ e.toHomologyIso k⟩
end WkRPCInvariance
end OneStepHomotopy

/-! ### Regularization compatibility and pull-back homotopy invariance -/

/-- `wkRegularizeFunctor` maps directional one-step homotopies in `sysWkPathC` to `sysWkRPC`. -/
theorem wkRegularizeFunctor_oneStep {X Y : WkPathC.{u}} {f g : X ⟶ Y}
    (h : sysWkPathC.OneStep f g) :
    sysWkRPC.OneStep (wkRegularizeFunctor.map f) (wkRegularizeFunctor.map g) := by
  obtain ⟨H, h0, h1⟩ := h
  exact ⟨⟨H.toFun, fun k q hq ↦ H.isWeakPathMorphism.regularize k q
      (PathComplex.regularize_cylinder_le X.complex k q hq)⟩,
    WkRPC.Hom.ext (congrArg WkPathC.Hom.toFun h0), WkRPC.Hom.ext (congrArg WkPathC.Hom.toFun h1)⟩
/-- `wkRegularizeFunctor` preserves homotopy of weak path morphisms. -/
theorem wkRegularizeFunctor_homotopic {X Y : WkPathC.{u}} {f g : X ⟶ Y}
    (h : sysWkPathC.Homotopic f g) :
    sysWkRPC.Homotopic (wkRegularizeFunctor.map f) (wkRegularizeFunctor.map g) := by
  induction h with
  | rel _ _ hs => exact (wkRegularizeFunctor_oneStep hs).homotopic
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
/-- `wkRegularizeFunctor` preserves homotopy equivalence of path complexes. -/
theorem wkRegularizeFunctor_objHomotopyEquiv {X Y : WkPathC.{u}}
    (h : sysWkPathC.ObjHomotopyEquiv X Y) :
    sysWkRPC.ObjHomotopyEquiv (wkRegularizeFunctor.obj X) (wkRegularizeFunctor.obj Y) := by
  obtain ⟨f, g, hfg, hgf⟩ := h
  refine ⟨wkRegularizeFunctor.map f, wkRegularizeFunctor.map g, ?_, ?_⟩
  · simpa [wkRegularizeFunctor.map_comp, wkRegularizeFunctor.map_id] using
      wkRegularizeFunctor_homotopic hfg
  · simpa [wkRegularizeFunctor.map_comp, wkRegularizeFunctor.map_id] using
      wkRegularizeFunctor_homotopic hgf

section PullbackInvariance
variable (𝔽 : Type v) [Field 𝔽] {C : Type u₁} [Category.{v₁} C] {X Y : WkPathC.{u}} {C₁ C₂ : C}

/-- `sysWkPathC`-homotopic morphisms induce chain-homotopic maps on `wkPathCOmegaFunctor`. -/
theorem sysWkPathC_homotopic_nonempty_homotopy {f g : X ⟶ Y} (h : sysWkPathC.Homotopic f g) :
    Nonempty (_root_.Homotopy ((wkPathCOmegaFunctor 𝔽).map f) ((wkPathCOmegaFunctor 𝔽).map g)) :=
  sysWkRPC_homotopic_nonempty_homotopy 𝔽 (wkRegularizeFunctor_homotopic h)
/-- `sysWkPathC`-homotopic morphisms induce identical maps on degree-`k` path homology. -/
theorem wkPathCHomologyFunctor_map_eq_of_homotopic {f g : X ⟶ Y}
    (h : sysWkPathC.Homotopic f g) (k : ℕ) :
    (wkPathCHomologyFunctor 𝔽 k).map f = (wkPathCHomologyFunctor 𝔽 k).map g :=
  pathHomologyFunctor_map_eq_of_homotopic 𝔽 (wkRegularizeFunctor_homotopic h) k
/-- `sysWkPathC`-homotopic morphisms induce identical maps on graded path homology. -/
theorem wkPathCGradedHomologyFunctor_map_eq_of_homotopic {f g : X ⟶ Y}
    (h : sysWkPathC.Homotopic f g) :
    (wkPathCGradedHomologyFunctor 𝔽).map f = (wkPathCGradedHomologyFunctor 𝔽).map g :=
  gradedPathHomologyFunctor_map_eq_of_homotopic 𝔽 (wkRegularizeFunctor_homotopic h)
/-- `sysWkPathC`-homotopy equivalent objects have isomorphic degree-`k` path homology. -/
theorem wkPathCHomologyFunctor_iso_of_objHomotopyEquiv
    (h : sysWkPathC.ObjHomotopyEquiv X Y) (k : ℕ) :
    Nonempty (((wkPathCHomologyFunctor 𝔽 k).obj X) ≅ ((wkPathCHomologyFunctor 𝔽 k).obj Y)) :=
  pathHomologyFunctor_iso_of_objHomotopyEquiv 𝔽 (wkRegularizeFunctor_objHomotopyEquiv h) k
/-- `sysWkPathC`-homotopy equivalent objects have isomorphic graded path homology. -/
theorem wkPathCGradedHomologyFunctor_iso_of_objHomotopyEquiv
    (h : sysWkPathC.ObjHomotopyEquiv X Y) :
    Nonempty
      (((wkPathCGradedHomologyFunctor 𝔽).obj X) ≅ ((wkPathCGradedHomologyFunctor 𝔽).obj Y)) :=
  gradedPathHomologyFunctor_iso_of_objHomotopyEquiv 𝔽 (wkRegularizeFunctor_objHomotopyEquiv h)
/-- Pull-back degree-`k` path homology invariance along any functor `μ : C ⥤ WkPathC`. -/
theorem pullback_sysWkPathC_homology_map_eq (μ : C ⥤ WkPathC.{u}) {f g : C₁ ⟶ C₂}
    (h : (sysWkPathC.pullback μ).Homotopic f g) (k : ℕ) :
    (μ ⋙ wkPathCHomologyFunctor 𝔽 k).map f = (μ ⋙ wkPathCHomologyFunctor 𝔽 k).map g :=
  wkPathCHomologyFunctor_map_eq_of_homotopic 𝔽 h.map_of_pullback k
/-- Pull-back graded path homology invariance along any functor `μ : C ⥤ WkPathC`. -/
theorem pullback_sysWkPathC_gradedHomology_map_eq (μ : C ⥤ WkPathC.{u}) {f g : C₁ ⟶ C₂}
    (h : (sysWkPathC.pullback μ).Homotopic f g) :
    (μ ⋙ wkPathCGradedHomologyFunctor 𝔽).map f = (μ ⋙ wkPathCGradedHomologyFunctor 𝔽).map g :=
  wkPathCGradedHomologyFunctor_map_eq_of_homotopic 𝔽 h.map_of_pullback
/-- Pull-back degree-`k` path homology isomorphism along any functor `μ : C ⥤ WkPathC`. -/
theorem pullback_sysWkPathC_homology_iso (μ : C ⥤ WkPathC.{u})
    (h : (sysWkPathC.pullback μ).ObjHomotopyEquiv C₁ C₂) (k : ℕ) :
    Nonempty
      (((μ ⋙ wkPathCHomologyFunctor 𝔽 k).obj C₁) ≅ ((μ ⋙ wkPathCHomologyFunctor 𝔽 k).obj C₂)) :=
  wkPathCHomologyFunctor_iso_of_objHomotopyEquiv 𝔽 h.map_of_pullback k
/-- Pull-back graded path homology isomorphism along any functor `μ : C ⥤ WkPathC`. -/
theorem pullback_sysWkPathC_gradedHomology_iso (μ : C ⥤ WkPathC.{u})
    (h : (sysWkPathC.pullback μ).ObjHomotopyEquiv C₁ C₂) :
    Nonempty (((μ ⋙ wkPathCGradedHomologyFunctor 𝔽).obj C₁) ≅
      ((μ ⋙ wkPathCGradedHomologyFunctor 𝔽).obj C₂)) :=
  wkPathCGradedHomologyFunctor_iso_of_objHomotopyEquiv 𝔽 h.map_of_pullback
/-- Pull-back degree-`k` path homology invariance along any functor `ν : C ⥤ WkRPC`. -/
theorem pullback_sysWkRPC_homology_map_eq (ν : C ⥤ WkRPC.{u}) {f g : C₁ ⟶ C₂}
    (h : (sysWkRPC.pullback ν).Homotopic f g) (k : ℕ) :
    (ν ⋙ pathHomologyFunctor 𝔽 k).map f = (ν ⋙ pathHomologyFunctor 𝔽 k).map g :=
  pathHomologyFunctor_map_eq_of_homotopic 𝔽 h.map_of_pullback k
/-- Pull-back graded path homology invariance along any functor `ν : C ⥤ WkRPC`. -/
theorem pullback_sysWkRPC_gradedHomology_map_eq (ν : C ⥤ WkRPC.{u}) {f g : C₁ ⟶ C₂}
    (h : (sysWkRPC.pullback ν).Homotopic f g) :
    (ν ⋙ gradedPathHomologyFunctor 𝔽).map f = (ν ⋙ gradedPathHomologyFunctor 𝔽).map g :=
  gradedPathHomologyFunctor_map_eq_of_homotopic 𝔽 h.map_of_pullback
/-- Pull-back degree-`k` path homology isomorphism along any functor `ν : C ⥤ WkRPC`. -/
theorem pullback_sysWkRPC_homology_iso (ν : C ⥤ WkRPC.{u})
    (h : (sysWkRPC.pullback ν).ObjHomotopyEquiv C₁ C₂) (k : ℕ) :
    Nonempty (((ν ⋙ pathHomologyFunctor 𝔽 k).obj C₁) ≅ ((ν ⋙ pathHomologyFunctor 𝔽 k).obj C₂)) :=
  pathHomologyFunctor_iso_of_objHomotopyEquiv 𝔽 h.map_of_pullback k
/-- Pull-back graded path homology isomorphism along any functor `ν : C ⥤ WkRPC`. -/
theorem pullback_sysWkRPC_gradedHomology_iso (ν : C ⥤ WkRPC.{u})
    (h : (sysWkRPC.pullback ν).ObjHomotopyEquiv C₁ C₂) :
    Nonempty (((ν ⋙ gradedPathHomologyFunctor 𝔽).obj C₁) ≅
      ((ν ⋙ gradedPathHomologyFunctor 𝔽).obj C₂)) :=
  gradedPathHomologyFunctor_iso_of_objHomotopyEquiv 𝔽 h.map_of_pullback
end PullbackInvariance

end Papers.arxiv_2411_04572
