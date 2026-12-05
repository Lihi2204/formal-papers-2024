module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashun Kumar, Geetha Venkataraman,
   "Conjugacy classes of completely reducible cyclic subgroups of GL$(2, q)$",
   arXiv:2409.07244 (v1), https://arxiv.org/abs/2409.07244v1,
   DOI: https://doi.org/10.1080/00927872.2023.2179634.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
public import Papers.arxiv_2409_07244.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RepresentationTheory.Maschke

/-!
# Natural $F[G]$-Module, Reducibility, and Complete Reducibility in $\mathrm{GL}(2, F)$

This module defines the natural two-dimensional $F$-linear representation of a subgroup
$G \le \mathrm{GL}(\mathrm{Fin}\,2, F)$ on $\mathrm{Fin}\,2 \to F$, together with irreducibility,
reducibility, and complete reducibility via the associated $F[G]$-module:

1. `naturalRep`, `IsIrreducibleSubgroup`, `IsReducibleSubgroup`, and
   `IsCompletelyReducibleSubgroup`.
2. Invariant-subspace and rank-one characterizations of reducibility, reducibility of diagonal
   subgroups, conjugation invariance of reducibility and irreducibility, and Maschke's criterion.
3. Over a finite field $F$, complete reducibility of any subgroup of order $m \mid |F| - 1$ and
   reducibility of any cyclic subgroup of order $m \mid |F| - 1$.

## Main declarations

* `Papers.arxiv_2409_07244.naturalRep`: natural representation of
  $G \le \mathrm{GL}(\mathrm{Fin}\,2, F)$ on $\mathrm{Fin}\,2 \to F$.
* `Papers.arxiv_2409_07244.IsIrreducibleSubgroup`,
  `Papers.arxiv_2409_07244.IsReducibleSubgroup`,
  `Papers.arxiv_2409_07244.IsCompletelyReducibleSubgroup`: module-theoretic irreducibility,
  reducibility, and complete reducibility of $G \le \mathrm{GL}(\mathrm{Fin}\,2, F)$.
* `Papers.arxiv_2409_07244.isReducibleSubgroup_iff_exists_finrank_one`: rank-one invariant
  subspace characterization of reducibility.
* `Papers.arxiv_2409_07244.isCompletelyReducibleSubgroup_of_dvd_card_sub_one`: complete
  reducibility of subgroups of order $m \mid |F| - 1$.
* `Papers.arxiv_2409_07244.isReducibleSubgroup_of_isCyclic_of_dvd_card_sub_one`: reducibility of
  cyclic subgroups of order $m \mid |F| - 1$.

## Source correspondence

* `main.tex` (`arXiv:2409.07244v1`), Section 1, lines 198 and 232
  (natural $\mathbb{F}_q G$-module $V = (\mathbb{F}_q)^2$, complete reducibility when
  $p \nmid |G|$, and reducibility of cyclic subgroups of order $m \mid q - 1$).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2409_07244

open Matrix
open scoped Pointwise Polynomial

/-! ### Natural $F[G]$-module, reducibility, and complete reducibility -/

section NaturalRepresentation

variable {F : Type*} [Field F]

/-- The natural $F$-linear representation of a subgroup $G \le \mathrm{GL}(\mathrm{Fin}\,2, F)$ on
$\mathrm{Fin}\,2 \to F$ by matrix-vector multiplication. -/
def naturalRep (G : Subgroup (GL (Fin 2) F)) : Representation F G (Fin 2 → F) where
  toFun g := Matrix.mulVecLin g.val.val
  map_one' := by
    ext v i
    simp
  map_mul' g h := by
    ext v i
    simp

/-- Linear map associated to `naturalRep G g`. -/
theorem naturalRep_def (G : Subgroup (GL (Fin 2) F)) (g : G) :
    naturalRep G g = Matrix.mulVecLin g.val.val := by
  rfl

@[simp]
theorem naturalRep_apply (G : Subgroup (GL (Fin 2) F)) (g : G) (v : Fin 2 → F) :
    naturalRep G g v = g.val.val.mulVec v := by
  rfl

/-- A subgroup $G \le \mathrm{GL}(\mathrm{Fin}\,2, F)$ is irreducible if the natural $F[G]$-module
$F^2$ is simple. -/
def IsIrreducibleSubgroup (G : Subgroup (GL (Fin 2) F)) : Prop :=
  IsSimpleModule (MonoidAlgebra F G) (naturalRep G).asModule

/-- Unfolding characterization of `IsIrreducibleSubgroup`. -/
theorem isIrreducibleSubgroup_def (G : Subgroup (GL (Fin 2) F)) :
    IsIrreducibleSubgroup G ↔ IsSimpleModule (MonoidAlgebra F G) (naturalRep G).asModule := by
  rfl

/-- Module irreducibility of `naturalRep G` coincides with Mathlib's
`Representation.IsIrreducible`. -/
theorem isIrreducibleSubgroup_iff_isIrreducible (G : Subgroup (GL (Fin 2) F)) :
    IsIrreducibleSubgroup G ↔ Representation.IsIrreducible (naturalRep G) := by
  exact (Representation.irreducible_iff_isSimpleModule_asModule (naturalRep G)).symm

/-- A subgroup $G \le \mathrm{GL}(\mathrm{Fin}\,2, F)$ is reducible if the natural $F[G]$-module
$F^2$ is not simple. -/
def IsReducibleSubgroup (G : Subgroup (GL (Fin 2) F)) : Prop :=
  ¬ IsSimpleModule (MonoidAlgebra F G) (naturalRep G).asModule

/-- Unfolding characterization of `IsReducibleSubgroup`. -/
theorem isReducibleSubgroup_def (G : Subgroup (GL (Fin 2) F)) :
    IsReducibleSubgroup G ↔ ¬ IsSimpleModule (MonoidAlgebra F G) (naturalRep G).asModule := by
  rfl

@[simp]
theorem not_isIrreducibleSubgroup_iff (G : Subgroup (GL (Fin 2) F)) :
    ¬ IsIrreducibleSubgroup G ↔ IsReducibleSubgroup G := by
  rfl

@[simp]
theorem not_isReducibleSubgroup_iff (G : Subgroup (GL (Fin 2) F)) :
    ¬ IsReducibleSubgroup G ↔ IsIrreducibleSubgroup G := by
  exact not_not

/-- A subgroup $G \le \mathrm{GL}(\mathrm{Fin}\,2, F)$ is completely reducible if the natural
$F[G]$-module $F^2$ is semisimple. -/
def IsCompletelyReducibleSubgroup (G : Subgroup (GL (Fin 2) F)) : Prop :=
  IsSemisimpleModule (MonoidAlgebra F G) (naturalRep G).asModule

/-- Unfolding characterization of `IsCompletelyReducibleSubgroup`. -/
theorem isCompletelyReducibleSubgroup_def (G : Subgroup (GL (Fin 2) F)) :
    IsCompletelyReducibleSubgroup G ↔
      IsSemisimpleModule (MonoidAlgebra F G) (naturalRep G).asModule := by
  rfl

/-- Complete reducibility of `naturalRep G` coincides with Mathlib's
`Representation.IsSemisimpleRepresentation`. -/
theorem isCompletelyReducibleSubgroup_iff_isSemisimple (G : Subgroup (GL (Fin 2) F)) :
    IsCompletelyReducibleSubgroup G ↔ Representation.IsSemisimpleRepresentation (naturalRep G) := by
  exact (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule
    (naturalRep G)).symm

/-- A subgroup $G \le \mathrm{GL}(\mathrm{Fin}\,2, F)$ is reducible if and only if $F^2$ admits a
proper nonzero $G$-invariant $F$-linear subspace. -/
theorem isReducibleSubgroup_iff_exists_invariant_submodule {G : Subgroup (GL (Fin 2) F)} :
    IsReducibleSubgroup G ↔
      ∃ W : Submodule F (Fin 2 → F),
        W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ g ∈ G, ∀ v ∈ W, g.val.mulVec v ∈ W := by
  rw [isReducibleSubgroup_def, ← Representation.irreducible_iff_isSimpleModule_asModule]
  have hbot_ne_top : (⊥ : Subrepresentation (naturalRep G)) ≠ ⊤ := by
    intro h
    have hsub : (⊥ : Submodule F (Fin 2 → F)) = ⊤ :=
      congrArg Subrepresentation.toSubmodule h
    have hmem : (![1, 0] : Fin 2 → F) ∈ (⊥ : Submodule F (Fin 2 → F)) := by
      rw [hsub]
      exact Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    have h0 : (![1, 0] : Fin 2 → F) 0 = 0 := congrFun hmem 0
    exact one_ne_zero h0
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · by_contra! hall
    apply hnot
    exact
      { exists_pair_ne := ⟨⊥, ⊤, hbot_ne_top⟩
        eq_bot_or_eq_top := fun σ ↦ by
          by_cases hbot : σ = ⊥
          · exact Or.inl hbot
          · refine Or.inr ?_
            have hWbot : σ.toSubmodule ≠ ⊥ := fun hW ↦
              hbot (Subrepresentation.toSubmodule_injective hW)
            by_contra htop
            have hWtop : σ.toSubmodule ≠ ⊤ := fun hW ↦
              htop (Subrepresentation.toSubmodule_injective hW)
            obtain ⟨g, hg, v, hv, hgv⟩ := hall σ.toSubmodule hWbot hWtop
            exact hgv (σ.apply_mem_toSubmodule ⟨g, hg⟩ hv) }
  · rintro ⟨W, hWbot, hWtop, hWinv⟩ hsimple
    let σ : Subrepresentation (naturalRep G) :=
      { toSubmodule := W
        apply_mem_toSubmodule := fun g _ hv ↦ hWinv g.1 g.2 _ hv }
    rcases hsimple.eq_bot_or_eq_top σ with hbot | htop
    · exact hWbot (congrArg Subrepresentation.toSubmodule hbot)
    · exact hWtop (congrArg Subrepresentation.toSubmodule htop)

/-- A subgroup $G \le \mathrm{GL}(\mathrm{Fin}\,2, F)$ is reducible if and only if $F^2$ admits a
one-dimensional $G$-invariant $F$-linear subspace. -/
theorem isReducibleSubgroup_iff_exists_finrank_one {G : Subgroup (GL (Fin 2) F)} :
    IsReducibleSubgroup G ↔
      ∃ W : Submodule F (Fin 2 → F),
        Module.finrank F W = 1 ∧ ∀ g ∈ G, ∀ v ∈ W, g.val.mulVec v ∈ W := by
  rw [isReducibleSubgroup_iff_exists_invariant_submodule]
  have htop_rank : Module.finrank F (Fin 2 → F) = 2 := by
    rw [Module.finrank_fin_fun]
  refine ⟨?_, ?_⟩
  · rintro ⟨W, hWbot, hWtop, hWinv⟩
    have hle : Module.finrank F W ≤ 2 := (Submodule.finrank_le W).trans_eq htop_rank
    have hne0 : Module.finrank F W ≠ 0 := by
      rwa [ne_eq, Submodule.finrank_eq_zero]
    have hne2 : Module.finrank F W ≠ 2 := fun h2 ↦
      hWtop (Submodule.eq_top_of_finrank_eq (h2.trans htop_rank.symm))
    exact ⟨W, by omega, hWinv⟩
  · rintro ⟨W, hrank, hWinv⟩
    have hWbot : W ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hrank
      exact zero_ne_one hrank
    have hWtop : W ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top, htop_rank] at hrank
      omega
    exact ⟨W, hWbot, hWtop, hWinv⟩

/-- Every subgroup contained in the diagonal torus `TauCeti.diagonalTorus F 2` is reducible. -/
theorem isReducibleSubgroup_of_le_diagonalTorus {G : Subgroup (GL (Fin 2) F)}
    (hG : G ≤ TauCeti.diagonalTorus F 2) : IsReducibleSubgroup G := by
  rw [isReducibleSubgroup_iff_exists_finrank_one]
  let e₀ : Fin 2 → F := ![1, 0]
  have he₀ : e₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  refine ⟨Submodule.span F {e₀}, finrank_span_singleton he₀, fun g hg v hv ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have hdiag : g.val 1 0 = 0 := (TauCeti.mem_diagonalTorus_iff.mp (hG hg)) (by decide)
  have hmul : g.val.mulVec (c • e₀) = (c * g.val 0 0) • e₀ := by
    ext i
    fin_cases i <;> simp [e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hdiag, mul_comm]
  rw [hmul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₀)

private theorem isReducibleSubgroup_conj_imp (g : GL (Fin 2) F) (G : Subgroup (GL (Fin 2) F))
    (hred : IsReducibleSubgroup G) :
    IsReducibleSubgroup (ConjAct.toConjAct g • G) := by
  rw [isReducibleSubgroup_iff_exists_finrank_one] at hred ⊢
  obtain ⟨W, hrank, hWinv⟩ := hred
  let e : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F) := (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv
  refine ⟨W.map (e : (Fin 2 → F) →ₗ[F] (Fin 2 → F)), ?_, ?_⟩
  · rw [LinearEquiv.finrank_map_eq e W, hrank]
  · intro k hk w hw
    rw [Subgroup.mem_smul_pointwise_iff_exists] at hk
    obtain ⟨h, hhG, rfl⟩ := hk
    obtain ⟨v, hvW, rfl⟩ := Submodule.mem_map.mp hw
    change (ConjAct.toConjAct g • h).val.mulVec (g.val.mulVec v) ∈
      W.map (e : (Fin 2 → F) →ₗ[F] (Fin 2 → F))
    rw [ConjAct.toConjAct_smul]
    have hvec : (g * h * g⁻¹).val.mulVec (g.val.mulVec v) = g.val.mulVec (h.val.mulVec v) := by
      simp [Matrix.mulVec_mulVec, mul_assoc]
    rw [hvec]
    exact Submodule.mem_map_of_mem (hWinv h hhG v hvW)

/-- Conjugating a subgroup $G \le \mathrm{GL}(\mathrm{Fin}\,2, F)$ preserves reducibility. -/
@[simp]
theorem isReducibleSubgroup_conj_iff (g : GL (Fin 2) F) (G : Subgroup (GL (Fin 2) F)) :
    IsReducibleSubgroup (ConjAct.toConjAct g • G) ↔ IsReducibleSubgroup G := by
  refine ⟨fun h ↦ ?_, isReducibleSubgroup_conj_imp g G⟩
  have h' := isReducibleSubgroup_conj_imp g⁻¹ (ConjAct.toConjAct g • G) h
  rwa [map_inv, inv_smul_smul] at h'

/-- By Maschke's theorem, any finite subgroup $G \le \mathrm{GL}(\mathrm{Fin}\,2, F)$ whose order
is nonzero in $F$ is completely reducible. -/
theorem isCompletelyReducibleSubgroup_of_card_ne_zero {G : Subgroup (GL (Fin 2) F)} [Finite G]
    (hcard : (Nat.card G : F) ≠ 0) : IsCompletelyReducibleSubgroup G := by
  have hne : NeZero (Nat.card G : F) := ⟨hcard⟩
  rw [isCompletelyReducibleSubgroup_def]
  infer_instance

end NaturalRepresentation

/-! ### Divisibility of $|F| - 1$ and reducibility of cyclic subgroups -/

/-- Any divisor $m$ of $|F| - 1$ for a finite field $F$ is strictly positive. -/
theorem pos_of_dvd_card_sub_one {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm : m ∣ Nat.card F - 1) : 0 < m := by
  have hgt : 1 < Nat.card F := Finite.one_lt_card
  exact Nat.pos_of_dvd_of_pos hm (Nat.sub_pos_of_lt hgt)

/-- Over a finite field $F$, any subgroup $H \le \mathrm{GL}(\mathrm{Fin}\,2, F)$ of order $m$
dividing $|F| - 1$ is completely reducible. -/
theorem isCompletelyReducibleSubgroup_of_dvd_card_sub_one {F : Type*} [Field F] [Finite F]
    {H : Subgroup (GL (Fin 2) F)} {m : ℕ} (hcard : Nat.card H = m)
    (hm : m ∣ Nat.card F - 1) : IsCompletelyReducibleSubgroup H := by
  classical
  cases nonempty_fintype F
  apply isCompletelyReducibleSubgroup_of_card_ne_zero
  rw [hcard]
  obtain ⟨k, hk⟩ := hm
  have hpos : 1 ≤ Nat.card F := Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  have hF : Nat.card F = m * k + 1 := by omega
  intro hm0
  have hcast : ((Nat.card F : ℕ) : F) = 0 := by
    rw [Nat.card_eq_fintype_card, FiniteField.cast_card_eq_zero]
  rw [hF, Nat.cast_add, Nat.cast_mul, hm0, zero_mul, zero_add, Nat.cast_one] at hcast
  exact one_ne_zero hcast

/-- Over a finite field $F$, any cyclic subgroup $H \le \mathrm{GL}(\mathrm{Fin}\,2, F)$ of order
$m$ dividing $|F| - 1$ is reducible. -/
theorem isReducibleSubgroup_of_isCyclic_of_dvd_card_sub_one {F : Type*} [Field F] [Finite F]
    {H : Subgroup (GL (Fin 2) F)} {m : ℕ} (hcyc : IsCyclic H) (hcard : Nat.card H = m)
    (hm : m ∣ Nat.card F - 1) : IsReducibleSubgroup H := by
  classical
  cases nonempty_fintype F
  obtain ⟨h, hh_gen⟩ := hcyc.exists_generator
  let A : Matrix (Fin 2) (Fin 2) F := h.val.val
  have hAq_sub : A ^ Fintype.card F - A = 0 := by
    obtain ⟨k, hk⟩ := hm
    have hCard : Fintype.card F - 1 = m * k := by
      rwa [← Nat.card_eq_fintype_card]
    have hpow_m : h ^ m = 1 := by
      rw [← hcard]
      exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard h)
    have hAm : A ^ m = 1 := by
      simpa [A] using congrArg (fun x : H ↦ x.val.val) hpow_m
    have hAq1 : A ^ (Fintype.card F - 1) = 1 := by
      rw [hCard, pow_mul, hAm, one_pow]
    have hq_pos : 1 ≤ Fintype.card F := Fintype.card_pos
    calc
      A ^ Fintype.card F - A = A ^ (Fintype.card F - 1 + 1) - A := by
        rw [Nat.sub_add_cancel hq_pos]
      _ = A ^ (Fintype.card F - 1) * A - A := by rw [pow_succ]
      _ = 1 * A - A := by rw [hAq1]
      _ = 0 := by simp
  let pF : F[X] := Polynomial.X ^ Fintype.card F - Polynomial.X
  let L : List F := pF.roots.toList
  have hpoly : (L.map fun x : F ↦ (Polynomial.X - Polynomial.C x : F[X])).prod = pF := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    have hmonic : pF.Monic :=
      Polynomial.monic_X_pow_sub (Polynomial.degree_X_le.trans_lt
        (by simpa using WithBot.coe_lt_coe.mpr Fintype.one_lt_card))
    have hdeg : pF.natDegree = Fintype.card F := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow (Fintype.card F)
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
        exact Fintype.one_lt_card
    have hcard_roots : Multiset.card pF.roots = pF.natDegree := by
      rw [FiniteField.roots_X_pow_card_sub_X (K := F), hdeg]
      exact Finset.card_univ
    exact Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard_roots
  have hprodA : (L.map fun x : F ↦ A - Matrix.scalar (Fin 2) x).prod = 0 := by
    have haeval := congrArg (Polynomial.aeval A) hpoly
    rw [map_list_prod, List.map_map, map_sub, map_pow, Polynomial.aeval_X] at haeval
    have hmap_eq :
        ((fun x : F ↦ (Polynomial.aeval A) (Polynomial.X - Polynomial.C x)) =
          fun x : F ↦ A - Matrix.scalar (Fin 2) x) := by
      funext x
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    change (L.map (fun x : F ↦ (Polynomial.aeval A) (Polynomial.X - Polynomial.C x))).prod =
      A ^ Fintype.card F - A at haeval
    rw [hmap_eq, hAq_sub] at haeval
    exact haeval
  have hdet_prod : (L.map fun x : F ↦ (A - Matrix.scalar (Fin 2) x).det).prod = 0 := by
    have hd := congrArg Matrix.detMonoidHom hprodA
    rw [map_list_prod, List.map_map] at hd
    change (L.map fun x : F ↦ (A - Matrix.scalar (Fin 2) x).det).prod =
      (0 : Matrix (Fin 2) (Fin 2) F).det at hd
    rwa [Matrix.det_zero] at hd
  obtain ⟨μ, -, hdet_zero⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hdet_prod)
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_zero
  have hv_eig : A.mulVec v = μ • v := by
    have hsub : A.mulVec v - (Matrix.scalar (Fin 2) μ).mulVec v = 0 := by
      rwa [← Matrix.sub_mulVec]
    have hsc : (Matrix.scalar (Fin 2) μ).mulVec v = μ • v := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hsc, sub_eq_zero] at hsub
    exact hsub
  have hpow_eig : ∀ n : ℕ, (h ^ n).val.val.mulVec v = (μ ^ n) • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ih,
        Matrix.mulVec_smul, hv_eig, smul_smul, pow_succ', mul_comm]
  rw [isReducibleSubgroup_iff_exists_finrank_one]
  refine ⟨Submodule.span F {v}, finrank_span_singleton hv_ne, fun g hg w hw ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hg_mem : (⟨g, hg⟩ : H) ∈ Subgroup.zpowers h := hh_gen ⟨g, hg⟩
  have hfin : IsOfFinOrder h := isOfFinOrder_of_finite h
  rw [← hfin.mem_powers_iff_mem_zpowers] at hg_mem
  obtain ⟨n, hn⟩ := hg_mem
  have hg_eq : g = (h ^ n).val := (congrArg Subtype.val hn).symm
  rw [hg_eq, Matrix.mulVec_smul, hpow_eig n, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

end Papers.arxiv_2409_07244
