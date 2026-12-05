module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Chacón, María Camila Ramírez,
   Armando Reyes, "Maps between schematic semi-graded rings", arXiv:2401.15631,
   https://arxiv.org/abs/2401.15631. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.OreLocalization.OreSet
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import PaperLib.RingTheory.TwoSidedIdeal.Mul
public import Papers.arxiv_2401_15631.SemiGradedRing

/-!
# Torsion Submodules, Schematic Semi-Graded Rings, and Goldman's Module of Quotients
Formalization of torsion elements and torsion submodules $T(M)$, Ore torsion submodules
$\kappa_S(M)$, schematic semi-graded rings, quotient schematicness under compatible semi-graded
ideals, $T$-injective and $T$-closed modules, and Goldman's module of quotients $Q(M)$ as an
$\mathsf{LSG}$ module from Section 2 and Section 3 of Andrés Chacón, María Camila Ramírez, and
Armando Reyes, *Maps between schematic semi-graded rings* (`arXiv:2401.15631v1`).
-/

@[expose] public section

namespace Papers.arxiv_2401_15631
open DirectSum OreLocalization

/-! ### 1. Torsion elements, torsion submodules `T(M)`, and Serre closure (Section 2) -/

section TorsionSubmodule
variable {R : Type*} [Ring R] (R_piece : ℤ → AddSubgroup R) [DirectSum.Decomposition R_piece]
/-- Monotonicity of powers of tail two-sided ideals: if `t₁ ≤ t₂` and `n₁ ≤ n₂`, then
`(tailTwoSidedIdeal R_piece t₂) ^ n₂ ≤ (tailTwoSidedIdeal R_piece t₁) ^ n₁`. -/
theorem tailTwoSidedIdeal_pow_le {t₁ t₂ n₁ n₂ : ℕ} (ht : t₁ ≤ t₂) (hn : n₁ ≤ n₂) :
    (tailTwoSidedIdeal R_piece t₂) ^ n₂ ≤ (tailTwoSidedIdeal R_piece t₁) ^ n₁ := by
  have hpow : (tailTwoSidedIdeal R_piece t₂) ^ n₁ ≤ (tailTwoSidedIdeal R_piece t₁) ^ n₁ := by
    clear hn; induction n₁ with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ]; exact TwoSidedIdeal.mul_le_mul ih (tailTwoSidedIdeal_anti
        R_piece ht)
  exact le_trans (TwoSidedIdeal.pow_anti hn) hpow
/-- An element `m` of an `R`-module `M` is a *torsion element* if there exist `n, t : ℕ` such
that `((tailTwoSidedIdeal R_piece t) ^ n) • m = 0`. -/
def IsTorsionElement {M : Type*} [AddCommGroup M] [Module R M] (m : M) : Prop :=
  ∃ n t : ℕ, ∀ a ∈ (tailTwoSidedIdeal R_piece t) ^ n, a • m = 0
theorem isTorsionElement_def {M : Type*} [AddCommGroup M] [Module R M]
    (m : M) : IsTorsionElement R_piece m =
      (∃ n t : ℕ, ∀ a ∈ (tailTwoSidedIdeal R_piece t) ^ n, a • m = 0) := rfl
@[simp]
theorem isTorsionElement_iff {M : Type*} [AddCommGroup M] [Module R M]
    (m : M) : IsTorsionElement R_piece m ↔
      ∃ n t : ℕ, ∀ a ∈ (tailTwoSidedIdeal R_piece t) ^ n, a • m = 0 := Iff.rfl
theorem isTorsionElement_zero {M : Type*} [AddCommGroup M] [Module R M]
    : IsTorsionElement R_piece (0 : M) := ⟨0, 0, fun a _ ↦ smul_zero a⟩
theorem isTorsionElement_add {M : Type*} [AddCommGroup M] [Module R M] {m₁ m₂ : M}
    (h₁ : IsTorsionElement R_piece m₁) (h₂ : IsTorsionElement R_piece m₂) :
    IsTorsionElement R_piece (m₁ + m₂) := by
  rcases h₁ with ⟨n₁, t₁, h₁⟩; rcases h₂ with ⟨n₂, t₂, h₂⟩
  exact ⟨max n₁ n₂, max t₁ t₂, fun a ha ↦ by
    rw [smul_add, h₁ a (tailTwoSidedIdeal_pow_le R_piece (le_max_left _ _) (le_max_left _ _) ha),
      h₂ a (tailTwoSidedIdeal_pow_le R_piece (le_max_right _ _) (le_max_right _ _) ha), add_zero]⟩
theorem isTorsionElement_smul {M : Type*} [AddCommGroup M] [Module R M] (r : R) {m : M}
    (hm : IsTorsionElement R_piece m) : IsTorsionElement R_piece (r • m) := by
  rcases hm with ⟨n, t, hm⟩; exact ⟨n, t, fun a ha ↦ by
    rw [← mul_smul]; exact hm (a * r) (TwoSidedIdeal.mul_mem_right _ a r ha)⟩
/-- The *torsion submodule* `T(M)` of an `R`-module `M`. -/
def torsionSubmodule (M : Type*) [AddCommGroup M] [Module R M] : Submodule R M where
  carrier := {m : M | IsTorsionElement R_piece m}; zero_mem' := isTorsionElement_zero R_piece
  add_mem' := isTorsionElement_add R_piece; smul_mem' := isTorsionElement_smul R_piece
theorem torsionSubmodule_def (M : Type*) [AddCommGroup M] [Module R M] :
    (torsionSubmodule R_piece M : Set M) = {m : M | IsTorsionElement R_piece m} := rfl
@[simp]
theorem mem_torsionSubmodule {M : Type*} [AddCommGroup M] [Module R M] {m : M} :
    m ∈ torsionSubmodule R_piece M ↔ IsTorsionElement R_piece m := Iff.rfl
/-- An `R`-module `M` is a *torsion module* if `torsionSubmodule R_piece M = ⊤`. -/
def IsTorsionModule (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  torsionSubmodule R_piece M = ⊤
theorem isTorsionModule_iff {M : Type*} [AddCommGroup M] [Module R M] :
    IsTorsionModule R_piece M ↔ ∀ m : M, IsTorsionElement R_piece m := by
  rw [IsTorsionModule, Submodule.eq_top_iff']; rfl
/-- An `R`-module `M` is *torsion-free* if `torsionSubmodule R_piece M = ⊥`. -/
def IsTorsionFreeModule (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  torsionSubmodule R_piece M = ⊥
theorem isTorsionFreeModule_iff {M : Type*} [AddCommGroup M] [Module R M] :
    IsTorsionFreeModule R_piece M ↔ ∀ m : M, IsTorsionElement R_piece m → m = 0 := by
  rw [IsTorsionFreeModule, Submodule.eq_bot_iff]; rfl
variable {R_piece}
theorem IsTorsionElement.map {M : Type*} [AddCommGroup M] [Module R M]
    {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) {m : M}
    (hm : IsTorsionElement R_piece m) : IsTorsionElement R_piece (f m) := by
  rcases hm with ⟨n, t, hm⟩; exact ⟨n, t, fun a ha ↦ by rw [← map_smul, hm a ha, map_zero]⟩
theorem torsionSubmodule_map_le {M : Type*} [AddCommGroup M] [Module R M]
    {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    (torsionSubmodule R_piece M).map f ≤ torsionSubmodule R_piece N := by
  rintro _ ⟨m, hm, rfl⟩; exact hm.map f
theorem torsionSubmodule_comap_of_injective {M : Type*} [AddCommGroup M] [Module R M]
    {N : Type*} [AddCommGroup N] [Module R N] {f : M →ₗ[R] N} (hf : Function.Injective f) :
    (torsionSubmodule R_piece N).comap f = torsionSubmodule R_piece M := by
  ext m; simp only [Submodule.mem_comap, mem_torsionSubmodule, isTorsionElement_iff]
  exact ⟨fun ⟨n, t, h⟩ ↦ ⟨n, t, fun a ha ↦ hf (by rw [map_smul, map_zero]; exact h a ha)⟩,
    fun ⟨n, t, h⟩ ↦ ⟨n, t, fun a ha ↦ by rw [← map_smul, h a ha, map_zero]⟩⟩
/-- Any submodule of a torsion module is a torsion module. -/
theorem IsTorsionModule.submodule {M : Type*} [AddCommGroup M] [Module R M]
    (hM : IsTorsionModule R_piece M) (N : Submodule R M) : IsTorsionModule R_piece N := by
  rw [isTorsionModule_iff] at hM ⊢; intro x; rcases hM (x : M) with ⟨n, t, hx⟩
  exact ⟨n, t, fun a ha ↦ Subtype.ext (hx a ha)⟩
/-- Any quotient of a torsion module is a torsion module. -/
theorem IsTorsionModule.quotient {M : Type*} [AddCommGroup M] [Module R M]
    (hM : IsTorsionModule R_piece M) (N : Submodule R M) : IsTorsionModule R_piece (M ⧸ N) := by
  rw [isTorsionModule_iff] at hM ⊢; intro q
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N q; exact (hM m).map (Submodule.mkQ N)
private lemma exists_tailPow_mul_subset_of_isNoetherianRing [IsNoetherianRing R]
    (I : TwoSidedIdeal R) (P : AddSubgroup R)
    (hgen : ∀ g ∈ I, ∃ n t : ℕ, ∀ b ∈ (tailTwoSidedIdeal R_piece t) ^ n, b * g ∈ P) :
    ∃ n t : ℕ, (((tailTwoSidedIdeal R_piece t) ^ n * I : TwoSidedIdeal R) : Set R) ⊆
      (P : Set R) := by classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I.asIdeal
  choose n_g t_g h_g using fun g : s ↦ hgen g.1
    (by rw [← TwoSidedIdeal.mem_asIdeal, ← hs]; exact Submodule.subset_span g.2)
  have hspan : ∀ a ∈ Submodule.span R (s : Set R),
      ∀ b ∈ (tailTwoSidedIdeal R_piece (s.attach.sup t_g)) ^ (s.attach.sup n_g), b * a ∈ P := by
    intro a ha; induction ha using Submodule.span_induction with
    | mem g hg => exact fun b hb ↦ h_g ⟨g, hg⟩ b (tailTwoSidedIdeal_pow_le R_piece
        (Finset.le_sup (f := t_g) (Finset.mem_attach s ⟨g, hg⟩))
        (Finset.le_sup (f := n_g) (Finset.mem_attach s ⟨g, hg⟩)) hb)
    | zero => intro b _; rw [mul_zero]; exact P.zero_mem
    | add x y _ _ ihx ihy => intro b hb; rw [mul_add]; exact P.add_mem (ihx b hb) (ihy b hb)
    | smul c x _ ihx => intro b hb; rw [smul_eq_mul, ← mul_assoc]
                        exact ihx (b * c) (TwoSidedIdeal.mul_mem_right _ b c hb)
  exact ⟨s.attach.sup n_g, s.attach.sup t_g, fun z hz ↦ TwoSidedIdeal.mul_induction_on hz
    (fun b hb a ha ↦ hspan a (hs.symm ▸ ha) b hb)
    P.zero_mem (fun _ _ hx hy ↦ P.add_mem hx hy) (fun _ hx ↦ P.neg_mem hx)⟩
/-- Serre extension closure: over a left Noetherian ring `R`, if `N` and `M ⧸ N` are torsion
modules, then `M` is a torsion module. -/
theorem IsTorsionModule.of_submodule_quotient {M : Type*} [AddCommGroup M] [Module R M]
    [IsNoetherianRing R] {N : Submodule R M}
    (hN : IsTorsionModule R_piece N) (hQ : IsTorsionModule R_piece (M ⧸ N)) :
    IsTorsionModule R_piece M := by
  rw [isTorsionModule_iff] at hN hQ ⊢; intro m
  rcases hQ (Submodule.Quotient.mk m) with ⟨n₁, t₁, hq⟩
  obtain ⟨n₂, t₂, hsub⟩ := exists_tailPow_mul_subset_of_isNoetherianRing
    ((tailTwoSidedIdeal R_piece t₁) ^ n₁)
    { carrier :=
      {x : R | x • m = 0}, zero_mem' := zero_smul R m
      add_mem' := fun hx hy ↦ by change (_ + _) • m = 0; rw [add_smul, hx, hy, add_zero]
      neg_mem' := fun hx ↦ by change (-_) • m = 0; rw [neg_smul, hx, neg_zero] } (fun g hg ↦ by
      have hgN : g • m ∈ N := by
        have h0 := hq g hg; rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          at h0
      rcases hN ⟨g • m, hgN⟩ with ⟨n_g, t_g, hb⟩; exact ⟨n_g, t_g, fun b hbm ↦ by
        change (b * g) • m = 0; rw [mul_smul]; exact congrArg Subtype.val (hb b hbm)⟩)
  refine ⟨n₂ + n₁, max t₁ t₂, fun z hz ↦ hsub ?_⟩; rw [pow_add] at hz
  exact TwoSidedIdeal.mul_le_mul (tailTwoSidedIdeal_pow_le R_piece (le_max_right t₁ t₂) le_rfl)
    (tailTwoSidedIdeal_pow_le R_piece (le_max_left t₁ t₂) le_rfl) hz
/-- Over a left Noetherian ring `R`, `M ⧸ torsionSubmodule R_piece M` is torsion-free. -/
theorem isTorsionFreeModule_quotient_torsionSubmodule [IsNoetherianRing R] (M : Type*)
    [AddCommGroup M] [Module R M]
    :
    IsTorsionFreeModule R_piece (M ⧸ torsionSubmodule R_piece M) := by
  rw [isTorsionFreeModule_iff]; intro q hq
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rw [Submodule.Quotient.mk_eq_zero]
  let P : Submodule R M := Submodule.span R {m} ⊔ torsionSubmodule R_piece M
  let T_P : Submodule R P := (torsionSubmodule R_piece M).comap P.subtype
  have hP_tors : IsTorsionModule R_piece P := IsTorsionModule.of_submodule_quotient (N := T_P)
    (by rw [isTorsionModule_iff]; rintro ⟨⟨x, hxP⟩, hx⟩
        rcases (mem_torsionSubmodule R_piece).mp hx with ⟨n, t, hx⟩
        exact ⟨n, t, fun a ha ↦ Subtype.ext (Subtype.ext (hx a ha))⟩)
    (by rw [isTorsionModule_iff]; intro y
        obtain ⟨⟨x, hxP⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        rcases Submodule.mem_sup.mp hxP with ⟨u, hu, v, hv, rfl⟩
        rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
        have heq : (Submodule.Quotient.mk ⟨r • m + v, hxP⟩ : P ⧸ T_P) =
            r • (Submodule.Quotient.mk
              ⟨m, Submodule.mem_sup_left (Submodule.mem_span_singleton_self m)⟩ : P ⧸ T_P) := by
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
          change (r • m + v) - r • m ∈ torsionSubmodule R_piece M; simpa using hv
        refine (congrArg (IsTorsionElement R_piece) heq).mpr ?_
        rcases isTorsionElement_smul R_piece r hq with ⟨n, t, hrm⟩; refine ⟨n, t, fun a ha ↦ ?_⟩
        rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
          Submodule.Quotient.mk_eq_zero]
        have h0 := hrm a ha
        rwa [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
          Submodule.Quotient.mk_eq_zero] at h0)
  rw [isTorsionModule_iff] at hP_tors
  rcases hP_tors ⟨m, Submodule.mem_sup_left (Submodule.mem_span_singleton_self m)⟩ with ⟨n, t, hm⟩
  exact ⟨n, t, fun a ha ↦ congrArg Subtype.val (hm a ha)⟩
end TorsionSubmodule
/-! ### 2. Schematic semi-graded rings, Ore torsion, and Proposition 3.10 (Sections 2–3) -/
section OreTorsion
variable {R : Type*} [Ring R]
/-- The Ore torsion submodule `κ_S(M) = {m ∈ M | ∃ s ∈ S, s • m = 0}` associated to a left
Ore submonoid `S`. -/
def oreTorsionSubmodule (S : Submonoid R) [OreLocalization.OreSet S]
    (M : Type*) [AddCommGroup M] [Module R M] : Submodule R M where
  carrier := {m : M | ∃ s ∈ S, s • m = 0}
  zero_mem' := ⟨1, S.one_mem, smul_zero 1⟩
  add_mem' := by
    rintro m₁ m₂ ⟨s₁, hs₁, hm₁⟩ ⟨s₂, hs₂, hm₂⟩
    exact ⟨(OreLocalization.oreDenom s₁ ⟨s₂, hs₂⟩ : R) * s₁,
      S.mul_mem (OreLocalization.oreDenom s₁ ⟨s₂, hs₂⟩).2 hs₁, by
        rw [smul_add, mul_smul, hm₁, smul_zero, zero_add, OreLocalization.ore_eq s₁ ⟨s₂, hs₂⟩,
          mul_smul, hm₂, smul_zero]⟩
  smul_mem' := by
    rintro r m ⟨s, hs, hm⟩
    exact ⟨OreLocalization.oreDenom r ⟨s, hs⟩, (OreLocalization.oreDenom r ⟨s, hs⟩).2, by
      rw [← mul_smul, OreLocalization.ore_eq r ⟨s, hs⟩, mul_smul, hm, smul_zero]⟩
end OreTorsion
section SchematicRings
variable {R : Type*} [Ring R] (R_piece : ℤ → AddSubgroup R)
/-- The positive-degree direct sum `R_+ = ⨁_{k ≥ 1} R_k` of a semi-graded ring. -/
def positiveDegreeSubgroup : AddSubgroup R := ⨆ k : ℕ, R_piece ((k + 1 : ℕ) : ℤ)
/-- A left Ore submonoid `S` of a positively semi-graded ring `(R, R_piece)` is *non-trivial*
(`main.tex`, Section 2) if `S ∩ R_+ ≠ ∅` where `R_+ = ⨁_{k ≥ 1} R_k`. -/
def IsNonTrivialLeftOreSet (S : Submonoid R) : Prop :=
  ((S : Set R) ∩ (positiveDegreeSubgroup R_piece : Set R)).Nonempty
/-- Definition 2.4 (`\label{def.schematic}`, `[CR22, Def. 4.1]`): a positively semi-graded left
Noetherian ring `(R, R_piece)` is *schematic* if there exists a finite family `S : Fin n →
Submonoid R` of non-trivial good left Ore sets such that for every tuple `x : ∀ i, S i`, some
power `(R_{≥ t})^m` is contained in the left ideal `∑_{i} R x_i`. -/
structure IsSchematicRing [DirectSum.Decomposition R_piece] : Prop where
  isPositivelySemiGraded : IsPositivelySemiGraded R_piece
  isNoetherianRing : IsNoetherianRing R
  exists_covering : ∃ (n : ℕ) (S : Fin n → Submonoid R)
    (hOre : ∀ i, OreLocalization.OreSet (S i)),
    (∀ i, @IsGoodLeftOreSet R _ R_piece (S i) (hOre i)) ∧
    (∀ i, IsNonTrivialLeftOreSet R_piece (S i)) ∧ (∀ x : ∀ i, S i, ∃ t m : ℕ,
      (((tailTwoSidedIdeal R_piece t) ^ m : TwoSidedIdeal R) : Set R) ⊆
        (Ideal.span (Set.range fun i ↦ (x i : R)) : Set R))
variable {R_piece}
theorem pow_mem_strictTwoSidedPiece {d : ℤ} {s : R} (hR : IsSemiGradedRing R_piece)
    (hs : s ∈ strictTwoSidedPiece R_piece d) (k : ℕ) :
    s ^ k ∈ strictTwoSidedPiece R_piece ((k : ℤ) * d) := by induction k with
  | zero => simpa using one_mem_strictTwoSidedPiece_zero hR
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact mul_mem_strictTwoSidedPiece ih hs
private lemma degree_pos_of_mem_positiveDegreeSubgroup [DirectSum.Decomposition R_piece]
    {d : ℤ} {y : R} (hy_piece : y ∈ R_piece d) (hy_pos : y ∈ positiveDegreeSubgroup R_piece)
    (hy_ne : y ≠ 0) : 1 ≤ d := by
  by_contra! hd
  have hcomp : (DirectSum.decompose R_piece y d : R) = 0 :=
    AddSubgroup.iSup_induction (fun k : ℕ ↦ R_piece ((k + 1 : ℕ) : ℤ))
      (C := fun w ↦ (DirectSum.decompose R_piece w d : R) = 0) hy_pos
      (fun k _ hw ↦ DirectSum.decompose_of_mem_ne R_piece hw (by omega))
      (by simp) (fun _ _ iha ihb ↦ by simp [iha, ihb])
  rw [DirectSum.decompose_of_mem_same R_piece hy_piece] at hcomp; exact hy_ne hcomp
private lemma exists_mem_ore_and_tailPow [DirectSum.Decomposition R_piece]
    (hR : IsSemiGradedRing R_piece) {S : Submonoid R} [OreLocalization.OreSet S]
    (hGood : IsGoodLeftOreSet R_piece S) (hNonTriv : IsNonTrivialLeftOreSet R_piece S)
    (k t : ℕ) : ∃ (y : S) (D : ℤ), (y : R) ∈ strictTwoSidedPiece R_piece D ∧
      (y : R) ∈ (tailTwoSidedIdeal R_piece t) ^ k := by
  obtain ⟨x, hxS, hx_pos⟩ := hNonTriv; rcases Set.mem_iUnion.mp (hGood.1 hxS) with ⟨d, hxd⟩
  by_cases hx0 : x = 0
  · exact ⟨⟨0, hx0 ▸ hxS⟩, 0, zero_mem _, zero_mem _⟩
  · have hd1 : 1 ≤ d :=
    degree_pos_of_mem_positiveDegreeSubgroup hxd.1.1 hx_pos hx0
    exact ⟨⟨(x ^ t) ^ k, Submonoid.pow_mem _ (Submonoid.pow_mem _ hxS t) k⟩,
      (k : ℤ) * ((t : ℤ) * d),
      pow_mem_strictTwoSidedPiece hR (pow_mem_strictTwoSidedPiece hR hxd t) k,
      TwoSidedIdeal.pow_mem_pow (piece_subset_tailTwoSidedIdeal R_piece (by nlinarith)
        (pow_mem_strictTwoSidedPiece hR hxd t).1.1) k⟩
/-- Over a schematic semi-graded ring with good left Ore covering `(S_i)_{i < n}`, the
intersection `⨅ i, κ_{S_i}(M)` equals the torsion submodule `T(M)` (`main.tex`, Section 2). -/
theorem iInf_oreTorsionSubmodule_eq_torsionSubmodule [DirectSum.Decomposition R_piece]
    (hR : IsSemiGradedRing R_piece) {n : ℕ} (S : Fin n → Submonoid R)
    (hOre : ∀ i, OreLocalization.OreSet (S i))
    (hGood : ∀ i, @IsGoodLeftOreSet R _ R_piece (S i) (hOre i))
    (hNonTriv : ∀ i, IsNonTrivialLeftOreSet R_piece (S i))
    (hCov : ∀ x : ∀ i, S i, ∃ t m : ℕ,
      (((tailTwoSidedIdeal R_piece t) ^ m : TwoSidedIdeal R) : Set R) ⊆
        (Ideal.span (Set.range fun i ↦ (x i : R)) : Set R))
    (M : Type*) [AddCommGroup M] [Module R M] :
    (⨅ i : Fin n, let _ := hOre i; oreTorsionSubmodule (S i) M) = torsionSubmodule R_piece M := by
  apply le_antisymm
  · intro m hm; rw [Submodule.mem_iInf] at hm; choose s hs hsm using fun i ↦ hm i
    obtain ⟨t, k, hsub⟩ := hCov fun i ↦ ⟨s i, hs i⟩; refine ⟨k, t, fun a ha ↦ ?_⟩
    have haspan : a ∈ Ideal.span (Set.range fun i ↦ s i) := hsub ha; clear ha
    induction haspan using Submodule.span_induction with
    | mem y hy => rcases hy with ⟨i, rfl⟩; exact hsm i
    | zero => exact zero_smul R m
    | add u v _ _ ihu ihv => rw [add_smul, ihu, ihv, add_zero]
    | smul c u _ ihu => rw [smul_eq_mul, mul_smul, ihu, smul_zero]
  · rintro m ⟨k, t, hm⟩; rw [Submodule.mem_iInf]; intro i
    obtain ⟨y, _, _, hy_pow⟩ := exists_mem_ore_and_tailPow hR (hGood i) (hNonTriv i) k t
    exact ⟨(y : R), y.2, hm _ hy_pow⟩
/-- For an `LSG` module `M` and a good left Ore set `S`, `κ_S(M)` is a semi-graded
submodule of `M` (`main.tex`, Section 2). -/
theorem isSemiGradedSubmodule_oreTorsionSubmodule {M : Type*} [AddCommGroup M] [Module R M]
    {M_piece : ℤ → AddSubgroup M} [DirectSum.Decomposition M_piece]
    (hM : IsLSGModule R_piece M_piece) {S : Submonoid R} [OreLocalization.OreSet S]
    (hS : IsGoodLeftOreSet R_piece S) :
    IsSemiGradedSubmodule M_piece (oreTorsionSubmodule S M) := by
  classical
  intro j m ⟨s, hsS, hsm⟩; rcases Set.mem_iUnion.mp (hS.1 hsS) with ⟨d, hsd⟩
  let dec := DirectSum.decompose M_piece; let f : ⨁ i : ℤ, M_piece i := ∑ k ∈ (dec m).support,
    DirectSum.of (fun i : ℤ ↦ M_piece i) (d + k)
      ⟨s • (dec m k : M), hM.2 d k s hsd.1 (dec m k : M) (dec m k).2⟩
  have hf0 : f = 0 := (DirectSum.Decomposition.isInternal M_piece).injective (by
    simp only [f, map_sum, DirectSum.coeAddMonoidHom_of, map_zero]
    rw [← Finset.smul_sum, DirectSum.sum_support_decompose M_piece m, hsm])
  refine ⟨s, hsS, ?_⟩
  by_cases hj : j ∈ (dec m).support
  · have hcomp : (f (d + j) : M) = 0 := by simp [hf0]
    dsimp only [f] at hcomp
    rwa [DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_eq_single j
        (fun k _ hkj ↦ by rw [DirectSum.of_eq_of_ne _ _ _ (by omega), ZeroMemClass.coe_zero])
        (fun hnot ↦ absurd hj hnot), DirectSum.of_eq_same] at hcomp
  · rw [show (dec m j : M) = 0 from
      congrArg Subtype.val (DFinsupp.notMem_support_iff (f := dec m).mp hj), smul_zero]
/-- For an `LSG` module `M` over a schematic semi-graded ring `R`, `T(M)` is a semi-graded
submodule of `M` (`main.tex`, Section 2). -/
theorem isSemiGradedSubmodule_torsionSubmodule [DirectSum.Decomposition R_piece]
    (hR : IsSemiGradedRing R_piece) (hSchem : IsSchematicRing R_piece)
    {M : Type*} [AddCommGroup M] [Module R M] {M_piece : ℤ → AddSubgroup M}
    [DirectSum.Decomposition M_piece] (hM : IsLSGModule R_piece M_piece) :
    IsSemiGradedSubmodule M_piece (torsionSubmodule R_piece M) := by
  obtain ⟨n, S, hOre, hGood, hNonTriv, hCov⟩ := hSchem.exists_covering
  rw [← iInf_oreTorsionSubmodule_eq_torsionSubmodule hR S hOre hGood hNonTriv hCov M]
  exact isSemiGradedSubmodule_iInf M_piece fun i ↦
    @isSemiGradedSubmodule_oreTorsionSubmodule R _ R_piece M _ _ M_piece _
      hM (S i) (hOre i) (hGood i)
/-- For an `LSG` module `M`, `M ⧸ T(M)` is an `LSG` `R`-module (`main.tex`, Section 2). -/
theorem isLSGModule_quotient_torsionSubmodule [DirectSum.Decomposition R_piece]
    {M : Type*} [AddCommGroup M] [Module R M]
    {M_piece : ℤ → AddSubgroup M} (hM : IsLSGModule R_piece M_piece) :
    IsLSGModule R_piece (quotientPiece M_piece (torsionSubmodule R_piece M)) := by
  refine ⟨isSemiGradedModule_quotientPiece hM.1 _, ?_⟩
  rintro n m r hr _ ⟨x, hx, rfl⟩; exact ⟨r • x, hM.2 n m r hr x hx, rfl⟩
private lemma twoSidedIdeal_map_pow_of_surjective {A B : Type*} [Ring A] [Ring B] (f : A →+* B)
    (hf : Function.Surjective f) (I : TwoSidedIdeal A) (m : ℕ) :
    (I ^ m).map f = (I.map f) ^ m := by induction m with
  | zero =>
    rw [pow_zero, pow_zero, TwoSidedIdeal.one_eq_top, TwoSidedIdeal.one_eq_top]
    exact TwoSidedIdeal.eq_top _ (TwoSidedIdeal.subset_span ⟨1, trivial, map_one f⟩)
  | succ k ih => rw [pow_succ, pow_succ, TwoSidedIdeal.map_mul_of_surjective f hf, ih]
private lemma mem_twoSidedIdeal_map_iff_of_surjective {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (hf : Function.Surjective f) (I : TwoSidedIdeal A) (y : B) :
    y ∈ I.map f ↔ y ∈ f '' (I : Set A) := by
  have hadd : ∀ {u v}, u ∈ f '' (I : Set A) → v ∈ f '' (I : Set A) → u + v ∈ f '' (I : Set A) :=
    fun ⟨a, ha, hae⟩ ⟨b, hb, hbe⟩ ↦ ⟨a + b, add_mem ha hb, by rw [map_add, hae, hbe]⟩
  have hneg : ∀ {u}, u ∈ f '' (I : Set A) → -u ∈ f '' (I : Set A) :=
    fun ⟨a, ha, hae⟩ ↦ ⟨-a, neg_mem ha, by rw [map_neg, hae]⟩
  have hml : ∀ {c u}, u ∈ f '' (I : Set A) → c * u ∈ f '' (I : Set A) :=
    fun {c _} ⟨a, ha, hae⟩ ↦ by
      obtain ⟨r, rfl⟩ := hf c;
      exact ⟨r * a, TwoSidedIdeal.mul_mem_left _ _ _ ha, by rw [map_mul, hae]⟩
  have hmr : ∀ {u c}, u ∈ f '' (I : Set A) → u * c ∈ f '' (I : Set A) :=
    fun {_ c} ⟨a, ha, hae⟩ ↦ by
      obtain ⟨r, rfl⟩ := hf c;
      exact ⟨a * r, TwoSidedIdeal.mul_mem_right _ _ _ ha, by rw [map_mul, hae]⟩
  let L := TwoSidedIdeal.mk' (f '' (I : Set A)) ⟨0, zero_mem _, map_zero _⟩ hadd hneg hml hmr
  have hL := TwoSidedIdeal.mem_mk' (f '' (I : Set A)) ⟨0, zero_mem _, map_zero _⟩
    hadd hneg hml hmr
  rw [show I.map f = L from le_antisymm (TwoSidedIdeal.span_le.mpr fun z hz' ↦ (hL z).mpr hz')
    (fun z hz' ↦ TwoSidedIdeal.subset_span ((hL z).mp hz')), hL]
private lemma isNoetherianRing_of_surjective_ringHom {A B : Type*} [Ring A] [Ring B]
    [IsNoetherianRing A] (f : A →+* B) (hf : Function.Surjective f) : IsNoetherianRing B := by
  classical
  rw [isNoetherianRing_iff, isNoetherian_def]; intro I; let I' : Submodule A A :=
    { carrier := f ⁻¹' (I : Set B), zero_mem' := by simp
      add_mem' := fun ha hb ↦ by simp [map_add, I.add_mem ha hb]
      smul_mem' := fun c {x} hx ↦ by
        simp only [Set.mem_preimage, smul_eq_mul, map_mul]; exact I.smul_mem (f c) hx }
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I'
  refine ⟨s.image f, le_antisymm (Submodule.span_le.mpr ?_) fun y hy ↦ ?_⟩
  · rw [Finset.coe_image]; rintro _ ⟨a, ha, rfl⟩
    change a ∈ I'; rw [← hs]; exact Submodule.subset_span (Finset.mem_coe.mpr ha)
  · obtain ⟨a, rfl⟩ :=
    hf y
    have haI' : a ∈ Submodule.span A (s : Set A) := by rw [hs]; exact hy
    clear hy; rw [Finset.coe_image]
    induction haI' using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add u v _ _ ihu ihv => rw [map_add]; exact add_mem ihu ihv
    | smul c u _ ihu => rw [smul_eq_mul, map_mul, ← smul_eq_mul]; exact Submodule.smul_mem _ _ ihu
private lemma nonempty_oreSet_map_of_isNoetherianRing {A B : Type*} [Ring A] [Ring B]
    [IsNoetherianRing B] (f : A →+* B) (hf : Function.Surjective f) (S : Submonoid A)
    [OreLocalization.OreSet S] : Nonempty (OreLocalization.OreSet (S.map f.toMonoidHom)) := by
  rw [OreLocalization.nonempty_oreSet_iff]; have hore_left : ∀ (b : B) (s' : S.map f.toMonoidHom),
      ∃ (b' : B) (t' : S.map f.toMonoidHom), (t' : B) * b = b' * (s' : B) := by
    intro b s'; obtain ⟨a, rfl⟩ := hf b; rcases s'.2 with ⟨s, hs, hse⟩
    refine ⟨f (OreLocalization.oreNum a ⟨s, hs⟩),
      ⟨f (OreLocalization.oreDenom a ⟨s, hs⟩), ⟨_, (OreLocalization.oreDenom a ⟨s, hs⟩).2, rfl⟩⟩,
      ?_⟩; change f (OreLocalization.oreDenom a ⟨s, hs⟩) * f a =
      f (OreLocalization.oreNum a ⟨s, hs⟩) * (s' : B); rw [← hse]
    exact (map_mul f _ _).symm.trans
      ((congrArg f (OreLocalization.ore_eq a ⟨s, hs⟩)).trans (map_mul f _ _))
  refine ⟨fun b₁ b₂ s' hmul ↦ ?_, hore_left⟩
  have hd : (b₁ - b₂) * (s' : B) = 0 := by rw [sub_mul, hmul, sub_self]
  let I : ℕ → Submodule B B := fun k ↦
    { carrier :=
      {x : B | x * (s' : B) ^ k = 0}, zero_mem' := zero_mul _
      add_mem' := fun hx hy ↦ by change (_ + _) * _ = 0; rw [add_mul, hx, hy, add_zero]
      smul_mem' := fun c {x} hx ↦ by
        change (c * x) * (s' : B) ^ k = 0; rw [mul_assoc, hx, mul_zero] }
  have hmono : Monotone I := fun m n hmn x hx ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    change x * (s' : B) ^ (m + k) = 0; rw [pow_add, ← mul_assoc, hx, zero_mul]
  obtain ⟨_, ⟨N, rfl⟩, hM_max⟩ :=
    (isNoetherian_iff.mp ‹IsNoetherianRing B›).has_min (Set.range I) (Set.range_nonempty I)
  have hstab : I (N + 1) = I N := le_antisymm (fun x hx ↦ by
    by_contra hxN; exact hM_max (I (N + 1)) ⟨N + 1, rfl⟩
      (lt_of_le_of_ne (hmono (Nat.le_succ N)) fun h ↦ hxN (h ▸ hx))) (hmono (Nat.le_succ N))
  obtain ⟨r', t', hore⟩ := hore_left (b₁ - b₂) ⟨(s' : B) ^ N, Submonoid.pow_mem _ s'.2 N⟩
  refine ⟨t', ?_⟩; rw [← sub_eq_zero, ← mul_sub]; have h0 : r' * (s' : B) ^ (N + 1) = 0 :=
    by
    rw [pow_succ, ← mul_assoc, ← hore, mul_assoc, hd, mul_zero]
  have hmem : r' ∈ I N := by rw [← hstab]; exact h0
  exact hore.trans hmem
/-- Proposition 3.10 (`\label{prop.quotient.schematic}`): if `R` is a schematic semi-graded ring
and `J` is a compatible semi-graded two-sided ideal of `R`, then `R / J` is schematic. -/
theorem IsCompatibleSGIdeal.isSchematicRing_quotient [DirectSum.Decomposition R_piece]
    (hR : IsSchematicRing R_piece) {J : TwoSidedIdeal R}
    (hCompat : IsCompatibleSGIdeal R_piece J) : @IsSchematicRing _ _ (quotientRingPiece R_piece J)
      (quotientRingDecomposition R_piece hCompat.1) := by
  let _ : DirectSum.Decomposition (quotientRingPiece R_piece J) :=
    quotientRingDecomposition R_piece hCompat.1
  let π := J.ringCon.mk'; have hπ_surj : Function.Surjective π := J.ringCon.mk'_surjective
  have hnoeth_quot : IsNoetherianRing J.ringCon.Quotient :=
    @isNoetherianRing_of_surjective_ringHom R J.ringCon.Quotient _ _ hR.isNoetherianRing π hπ_surj
  refine ⟨fun n hn ↦ ?_, hnoeth_quot, ?_⟩
  · refine le_bot_iff.mp fun x ⟨r, hr, hre⟩ ↦ ?_
    rw [hR.isPositivelySemiGraded n hn] at hr
    rw [← hre, (AddSubgroup.mem_bot.mp hr : r = 0), map_zero]; rfl
  · obtain ⟨n, S, hOre, hGood, hNonTriv, hCov⟩ := hR.exists_covering
    let S' : Fin n → Submonoid J.ringCon.Quotient := fun i ↦ (S i).map π.toMonoidHom
    let hOre' : ∀ i, OreLocalization.OreSet (S' i) := fun i ↦ Classical.choice
      (@nonempty_oreSet_map_of_isNoetherianRing R J.ringCon.Quotient _ _ hnoeth_quot π hπ_surj
        (S i) (hOre i))
    refine ⟨n, S', hOre', fun i ↦ ?_, fun i ↦ ?_, fun x' ↦ ?_⟩
    · refine ⟨?_, ?_⟩
      · rintro _ ⟨s, hs, rfl⟩; rcases Set.mem_iUnion.mp ((hGood i).1 hs) with ⟨d, hsd⟩
        refine Set.mem_iUnion.mpr ⟨d, ⟨AddSubgroup.mem_map_of_mem _ hsd.1.1, ?_⟩, ?_⟩
        · rintro m _ ⟨h, hh, rfl⟩; change π s * π h ∈ quotientRingPiece R_piece J (d + m)
          rw [← map_mul]; exact AddSubgroup.mem_map_of_mem _ (hsd.1.2 m h hh)
        · rintro m _ ⟨h, hh, rfl⟩; change π h * π s ∈ quotientRingPiece R_piece J (d + m)
          rw [← map_mul]; exact AddSubgroup.mem_map_of_mem _ (hsd.2 m h hh)
      · refine ⟨?_, @OreLocalization.ore_eq J.ringCon.Quotient _ (S' i) (hOre' i) 1 1⟩
        rintro _ ⟨s, hs, rfl⟩ r_bar hr_bar; rcases Set.mem_iUnion.mp hr_bar with ⟨d, hrd⟩
        obtain ⟨r, hr, rfl⟩ := hCompat.exists_lift_strictRightPiece (R_piece := R_piece) hrd
        obtain ⟨u, hu, v, hv, huv⟩ := (hGood i).2.1 s hs r (Set.mem_iUnion.mpr ⟨d, hr⟩)
        rcases Set.mem_iUnion.mp hu with ⟨m, hum⟩
        refine ⟨π u, Set.mem_iUnion.mpr ⟨m, map_strictRightPiece_le R_piece J m ⟨u, hum, rfl⟩⟩,
          π v, ⟨v, hv, rfl⟩, ?_⟩; change π u * π s = π v * π r; rw [← map_mul, ← map_mul, huv]
    · obtain ⟨y, hyS, hy_pos⟩ := hNonTriv i
      refine ⟨π y, ⟨y, hyS, rfl⟩,
        AddSubgroup.iSup_induction (fun k : ℕ ↦ R_piece ((k + 1 : ℕ) : ℤ))
          (C := fun w ↦ π w ∈ positiveDegreeSubgroup (quotientRingPiece R_piece J)) hy_pos
          (fun k _ hw ↦ AddSubgroup.mem_iSup_of_mem k (AddSubgroup.mem_map_of_mem _ hw))
          (by simp) (fun _ _ iha ihb ↦ by rw [map_add]; exact add_mem iha ihb)⟩
    · choose s hs hse using fun i : Fin n ↦ (x' i).2
      obtain ⟨t, m, hsub⟩ := hCov fun i ↦ ⟨s i, hs i⟩; refine ⟨t, m, fun z_bar hz_bar ↦ ?_⟩
      have hmap_pow : ((tailTwoSidedIdeal R_piece t) ^ m).map π =
          (tailTwoSidedIdeal (quotientRingPiece R_piece J) t) ^ m := by
        rw [twoSidedIdeal_map_pow_of_surjective π hπ_surj]; congr 1; apply TwoSidedIdeal.ext
        intro w; rw [mem_twoSidedIdeal_map_iff_of_surjective π hπ_surj]
        exact Set.ext_iff.mp (image_tailTwoSidedIdeal_mk' R_piece t) w
      rw [← hmap_pow, SetLike.mem_coe,
        mem_twoSidedIdeal_map_iff_of_surjective π hπ_surj] at hz_bar
      rcases hz_bar with ⟨z, hz, rfl⟩
      have hzspan : z ∈ Ideal.span (Set.range fun i ↦ s i) := hsub hz; clear hz
      induction hzspan using Submodule.span_induction with
      | mem y hy => rcases hy with ⟨i, rfl⟩; change (π.toMonoidHom (s i) : _) ∈ _
                    rw [hse i]; exact Ideal.subset_span ⟨i, rfl⟩
      | zero => simp
      | add u v _ _ ihu ihv => rw [map_add]; exact add_mem ihu ihv
      | smul c u _ ihu =>
        rw [smul_eq_mul, map_mul, ← smul_eq_mul]; exact Ideal.mul_mem_left _ (π c) ihu
end SchematicRings
/-! ### 3. `T`-injective, `T`-closed modules, and Goldman's module of quotients `Q(M)` -/
section GoldmanQuotient
universe w u v
/-- Definition 3.8 (`Mod-R`): an `R`-module `E` is *`T`-injective* if for every `R`-module `M` and
submodule `N` with `M ⧸ N` torsion, every `R`-linear map `N →ₗ[R] E` extends to `M →ₗ[R] E`. -/
def IsTInjectiveMod {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R)
    [DirectSum.Decomposition R_piece] (E : Type v) [AddCommGroup E] [Module R E] : Prop :=
  ∀ (M : Type w) [AddCommGroup M] [Module R M] (N : Submodule R M),
    IsTorsionModule R_piece (M ⧸ N) → ∀ f : N →ₗ[R] E, ∃ g : M →ₗ[R] E, ∀ x : N, g x = f x
/-- Definition 3.8 (`Mod-R`): an `R`-module `E` is *`T`-closed* if for every `R`-module `M`
and submodule `N` with `M ⧸ N` torsion, every `R`-linear map `N →ₗ[R] E` extends uniquely to
`M →ₗ[R] E`. -/
def IsTClosedMod {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R)
    [DirectSum.Decomposition R_piece] (E : Type v) [AddCommGroup E] [Module R E] : Prop :=
  ∀ (M : Type w) [AddCommGroup M] [Module R M] (N : Submodule R M),
    IsTorsionModule R_piece (M ⧸ N) → ∀ f : N →ₗ[R] E, ∃! g : M →ₗ[R] E, ∀ x : N, g x = f x
private lemma isTClosedMod_of_torsionFree_and_isTInjectiveMod {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) [DirectSum.Decomposition R_piece]
    {E : Type v} [AddCommGroup E] [Module R E]
    (hTF : IsTorsionFreeModule R_piece E) (hInj : IsTInjectiveMod.{w} R_piece E) :
    IsTClosedMod.{w} R_piece E := by
  intro M _ _ N hTors f; obtain ⟨g, hg⟩ := hInj M N hTors f
  refine ⟨g, hg, fun g' hg' ↦ LinearMap.ext fun m ↦ ?_⟩
  rw [← sub_eq_zero]; rw [isTorsionFreeModule_iff] at hTF; rw [isTorsionModule_iff] at hTors
  rcases hTors (Submodule.Quotient.mk m) with ⟨n, t, hm⟩; refine hTF _ ⟨n, t, fun a ha ↦ ?_⟩
  have haN : a • m ∈ N := by
    have h0 := hm a ha; rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
  rw [← LinearMap.sub_apply, ← map_smul, LinearMap.sub_apply, sub_eq_zero]
  exact (hg' ⟨a • m, haN⟩).trans (hg ⟨a • m, haN⟩).symm
/-- Characterization of `T`-closed modules in `Mod-R` (`main.tex`, Section 3): `E` is `T`-closed
if and only if `E` is `T`-torsion-free and `T`-injective. -/
theorem isTClosedMod_iff_torsionFree_and_isTInjectiveMod {R : Type u} [Ring R]
    (R_piece : ℤ → AddSubgroup R) [DirectSum.Decomposition R_piece]
    (E : Type v) [AddCommGroup E] [Module R E] :
    IsTClosedMod.{max u w} R_piece E ↔
      IsTorsionFreeModule R_piece E ∧ IsTInjectiveMod.{max u w} R_piece E := by
  refine ⟨fun hClosed ↦ ⟨?_, fun M _ _ N hT f ↦ (hClosed M N hT f).exists⟩,
    fun ⟨hTF, hInj⟩ ↦ isTClosedMod_of_torsionFree_and_isTInjectiveMod R_piece hTF hInj⟩
  rw [isTorsionFreeModule_iff]; intro e ⟨n, t, he⟩; let toUp : R →ₗ[R] ULift.{max u w} R :=
    { toFun := ULift.up, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let N := Submodule.map toUp ((tailTwoSidedIdeal R_piece t) ^ n).asIdeal
  have hTors : IsTorsionModule R_piece (ULift.{max u w} R ⧸ N) := by
    rw [isTorsionModule_iff]; intro q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
    exact ⟨n, t, fun a ha ↦ by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact ⟨a * x.down, TwoSidedIdeal.mul_mem_right _ a x.down ha, rfl⟩⟩
  let g₂ : ULift.{max u w} R →ₗ[R] E :=
    { toFun := fun x ↦ x.down • e, map_add' := fun _ _ ↦ add_smul _ _ e,
      map_smul' := fun r x ↦ mul_smul r x.down e }
  have heq : g₂ = 0 := (hClosed (ULift.{max u w} R) N hTors 0).unique
    (fun x ↦ by
      rcases x.2 with ⟨a, ha, hax⟩; have h1 : x.1.down = a := congrArg ULift.down hax.symm
      change x.1.down • e = 0; rw [h1]; exact he a ha)
    (fun _ ↦ rfl)
  simpa [g₂] using LinearMap.congr_fun heq (ULift.up 1)
section Construction
variable {R : Type u} [Ring R] (R_piece : ℤ → AddSubgroup R) [DirectSum.Decomposition R_piece]
/-- The left ideal `((R_{≥ p.2}) ^ p.1).asIdeal` indexed by `(n, t) = (p.1, p.2)`. -/
abbrev TailPowerIdeal (p : ℕ × ℕ) : Ideal R := ((tailTwoSidedIdeal R_piece p.2) ^ p.1).asIdeal
/-- Canonical inclusion `TailPowerIdeal R_piece q →ₗ[R] TailPowerIdeal R_piece p` for
`p.1 ≤ q.1` and `p.2 ≤ q.2`. -/
def TailPowerIdeal.incl {p q : ℕ × ℕ} (hp : p.1 ≤ q.1) (hq : p.2 ≤ q.2) :
    TailPowerIdeal R_piece q →ₗ[R] TailPowerIdeal R_piece p :=
  Submodule.inclusion (tailTwoSidedIdeal_pow_le R_piece hq hp)
/-- Pre-elements of Goldman's module of quotients `Q(M)`: pairs `((n, t), φ)` where
`φ : R_{≥ t}^n →ₗ[R] M ⧸ T(M)`. -/
structure GoldmanPre (M : Type v) [AddCommGroup M] [Module R M] where
  /-- Pair `(n, t)` indexing the domain ideal `R_{≥ t}^n`. -/
  deg : ℕ × ℕ
  /-- `R`-linear map `R_{≥ t}^n →ₗ[R] M ⧸ T(M)`. -/
  hom : TailPowerIdeal R_piece deg →ₗ[R] (M ⧸ torsionSubmodule R_piece M)
/-- Two representatives in `GoldmanPre R_piece M` are equivalent if they agree on some
smaller tail power ideal `R_{≥ t}^n`. -/
def GoldmanRel {M : Type v} [AddCommGroup M] [Module R M] (x y : GoldmanPre R_piece M) : Prop :=
  ∃ (n t : ℕ) (hx1 : x.deg.1 ≤ n) (hx2 : x.deg.2 ≤ t) (hy1 : y.deg.1 ≤ n) (hy2 : y.deg.2 ≤ t),
    x.hom.comp (TailPowerIdeal.incl R_piece (q := (n, t)) hx1 hx2) =
      y.hom.comp (TailPowerIdeal.incl R_piece (q := (n, t)) hy1 hy2)
lemma goldmanRel_equivalence (M : Type v) [AddCommGroup M] [Module R M] :
    Equivalence (GoldmanRel R_piece (M := M)) where
  refl x := ⟨x.deg.1, x.deg.2, le_rfl, le_rfl, le_rfl, le_rfl, rfl⟩
  symm := fun ⟨n, t, hx1, hx2, hy1, hy2, h⟩ ↦ ⟨n, t, hy1, hy2, hx1, hx2, h.symm⟩
  trans := by
    rintro x y z ⟨n₁, t₁, hx1, hx2, hy1, hy2, hxy⟩ ⟨n₂, t₂, hy1', hy2', hz1, hz2, hyz⟩
    exact ⟨max n₁ n₂, max t₁ t₂, le_trans hx1 (le_max_left _ _),
      le_trans hx2 (le_max_left _ _), le_trans hz1 (le_max_right _ _),
      le_trans hz2 (le_max_right _ _), LinearMap.ext fun ⟨a, ha⟩ ↦
        (LinearMap.congr_fun hxy ⟨a, tailTwoSidedIdeal_pow_le R_piece
          (le_max_left t₁ t₂) (le_max_left n₁ n₂) ha⟩).trans
        (LinearMap.congr_fun hyz ⟨a, tailTwoSidedIdeal_pow_le R_piece
          (le_max_right t₁ t₂) (le_max_right n₁ n₂) ha⟩)⟩
/-- Setoid on `GoldmanPre R_piece M` defining Goldman's module of quotients. -/
def goldmanSetoid (M : Type v) [AddCommGroup M] [Module R M] : Setoid (GoldmanPre R_piece M) :=
  ⟨GoldmanRel R_piece, goldmanRel_equivalence R_piece M⟩
/-- Goldman's module of quotients `Q(M) = varinjlim_{n, t} Hom_R(R_{≥ t}^n, M ⧸ T(M))`
(`main.tex`, Section 3). -/
def GoldmanQuotient (M : Type v) [AddCommGroup M] [Module R M] : Type (max u v) :=
  Quotient (goldmanSetoid R_piece M)
/-- Addition on representatives of Goldman's module of quotients. -/
def goldmanAddPre {M : Type v} [AddCommGroup M] [Module R M]
    (x y : GoldmanPre R_piece M) : GoldmanPre R_piece M where
  deg := (max x.deg.1 y.deg.1, max x.deg.2 y.deg.2)
  hom := x.hom.comp (TailPowerIdeal.incl R_piece (le_max_left _ _) (le_max_left _ _)) +
    y.hom.comp (TailPowerIdeal.incl R_piece (le_max_right _ _) (le_max_right _ _))
lemma goldmanAddPre_congr {M : Type v} [AddCommGroup M] [Module R M]
    {x₁ x₂ y₁ y₂ : GoldmanPre R_piece M}
    (hx : GoldmanRel R_piece x₁ x₂) (hy : GoldmanRel R_piece y₁ y₂) :
    GoldmanRel R_piece (goldmanAddPre R_piece x₁ y₁) (goldmanAddPre R_piece x₂ y₂) := by
  rcases hx with ⟨nx, tx, hx1, hx2, hx1', hx2', hxeq⟩
  rcases hy with ⟨ny, ty, hy1, hy2, hy1', hy2', hyeq⟩
  refine ⟨max (max nx ny) (max (max x₁.deg.1 y₁.deg.1) (max x₂.deg.1 y₂.deg.1)),
    max (max tx ty) (max (max x₁.deg.2 y₁.deg.2) (max x₂.deg.2 y₂.deg.2)),
    le_trans (le_max_left _ _) (le_max_right _ _), le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩; ext ⟨a, ha⟩
  exact congrArg₂ (· + ·)
    (LinearMap.congr_fun hxeq ⟨a, tailTwoSidedIdeal_pow_le R_piece
      (le_trans (le_max_left tx ty) (le_max_left _ _))
      (le_trans (le_max_left nx ny) (le_max_left _ _)) ha⟩)
    (LinearMap.congr_fun hyeq ⟨a, tailTwoSidedIdeal_pow_le R_piece
      (le_trans (le_max_right tx ty) (le_max_left _ _))
      (le_trans (le_max_right nx ny) (le_max_left _ _)) ha⟩)
/-- Negation on representatives of Goldman's module of quotients. -/
def goldmanNegPre {M : Type v} [AddCommGroup M] [Module R M]
    (x : GoldmanPre R_piece M) : GoldmanPre R_piece M := ⟨x.deg, -x.hom⟩
lemma goldmanNegPre_congr {M : Type v} [AddCommGroup M] [Module R M]
    {x₁ x₂ : GoldmanPre R_piece M} (hx : GoldmanRel R_piece x₁ x₂) :
    GoldmanRel R_piece (goldmanNegPre R_piece x₁) (goldmanNegPre R_piece x₂) := by
  rcases hx with ⟨n, t, hx1, hx2, hx1', hx2', hxeq⟩; refine ⟨n, t, hx1, hx2, hx1', hx2', ?_⟩
  ext ⟨a, ha⟩; simpa [goldmanNegPre] using congrArg Neg.neg (LinearMap.congr_fun hxeq ⟨a, ha⟩)
/-- Right multiplication by `r : R` as a left `R`-linear endomorphism of `TailPowerIdeal`. -/
def rightMulTail (p : ℕ × ℕ) (r : R) :
    TailPowerIdeal R_piece p →ₗ[R] TailPowerIdeal R_piece p where
  toFun x := ⟨(x : R) * r, TwoSidedIdeal.mul_mem_right _ (x : R) r x.2⟩
  map_add' x y := Subtype.ext (add_mul (x : R) (y : R) r)
  map_smul' c x := Subtype.ext (mul_assoc c (x : R) r)
/-- Left `R`-scalar multiplication on representatives of Goldman's module of quotients. -/
def goldmanSmulPre {M : Type v} [AddCommGroup M] [Module R M]
    (r : R) (x : GoldmanPre R_piece M) : GoldmanPre R_piece M :=
  ⟨x.deg, x.hom.comp (rightMulTail R_piece x.deg r)⟩
lemma goldmanSmulPre_congr {M : Type v} [AddCommGroup M] [Module R M]
    (r : R) {x₁ x₂ : GoldmanPre R_piece M}
    (hx : GoldmanRel R_piece x₁ x₂) :
    GoldmanRel R_piece (goldmanSmulPre R_piece r x₁) (goldmanSmulPre R_piece r x₂) := by
  rcases hx with ⟨n, t, hx1, hx2, hx1', hx2', hxeq⟩; refine ⟨n, t, hx1, hx2, hx1', hx2', ?_⟩
  ext ⟨a, ha⟩; exact LinearMap.congr_fun hxeq ⟨a * r, TwoSidedIdeal.mul_mem_right _ a r ha⟩
/-- Canonical projection `GoldmanPre R_piece M → GoldmanQuotient R_piece M`. -/
def goldmanMk {M : Type v} [AddCommGroup M] [Module R M] (x : GoldmanPre R_piece M) :
    GoldmanQuotient R_piece M := Quotient.mk (goldmanSetoid R_piece M) x
lemma goldmanMk_ext {M : Type v} [AddCommGroup M] [Module R M]
    {x y : GoldmanPre R_piece M} (n t : ℕ)
    (hx1 : x.deg.1 ≤ n) (hx2 : x.deg.2 ≤ t) (hy1 : y.deg.1 ≤ n) (hy2 : y.deg.2 ≤ t)
    (h : ∀ a (ha : a ∈ (tailTwoSidedIdeal R_piece t) ^ n),
      x.hom ⟨a, tailTwoSidedIdeal_pow_le R_piece hx2 hx1 ha⟩ =
        y.hom ⟨a, tailTwoSidedIdeal_pow_le R_piece hy2 hy1 ha⟩) :
    goldmanMk R_piece x = goldmanMk R_piece y :=
  Quotient.sound ⟨n, t, hx1, hx2, hy1, hy2, LinearMap.ext fun ⟨a, ha⟩ ↦ h a ha⟩
instance instZeroGoldmanQuotient {M : Type v} [AddCommGroup M] [Module R M]
    : Zero (GoldmanQuotient R_piece M) := ⟨goldmanMk R_piece ⟨(0, 0), 0⟩⟩
instance instAddGoldmanQuotient {M : Type v} [AddCommGroup M] [Module R M]
    : Add (GoldmanQuotient R_piece M) :=
  ⟨Quotient.lift₂ (fun x y ↦ goldmanMk R_piece (goldmanAddPre R_piece x y))
    (fun _ _ _ _ hx hy ↦ Quotient.sound (goldmanAddPre_congr R_piece hx hy))⟩
instance instNegGoldmanQuotient {M : Type v} [AddCommGroup M] [Module R M]
    : Neg (GoldmanQuotient R_piece M) :=
  ⟨Quotient.lift (fun x ↦ goldmanMk R_piece (goldmanNegPre R_piece x))
    (fun _ _ hx ↦ Quotient.sound (goldmanNegPre_congr R_piece hx))⟩
noncomputable instance instAddCommGroupGoldmanQuotient {M : Type v} [AddCommGroup M] [Module R M]
    : AddCommGroup (GoldmanQuotient R_piece M) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; exact goldmanMk_ext R_piece (max (max x.deg.1 y.deg.1) z.deg.1)
      (max (max x.deg.2 y.deg.2) z.deg.2) le_rfl le_rfl
      (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
        (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)))
      (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
        (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)))
      fun _ _ ↦ add_assoc _ _ _
  zero_add := by
    rintro ⟨x⟩; exact goldmanMk_ext R_piece (max 0 x.deg.1) (max 0 x.deg.2)
      le_rfl le_rfl (le_max_right _ _) (le_max_right _ _) fun _ _ ↦ zero_add _
  add_zero := by
    rintro ⟨x⟩; exact goldmanMk_ext R_piece (max x.deg.1 0) (max x.deg.2 0)
      le_rfl le_rfl (le_max_left _ _) (le_max_left _ _) fun _ _ ↦ add_zero _
  neg_add_cancel := by
    rintro ⟨x⟩; exact goldmanMk_ext R_piece x.deg.1 x.deg.2 (Nat.max_eq_left le_rfl).le
      (Nat.max_eq_left le_rfl).le (Nat.zero_le _) (Nat.zero_le _) fun _ _ ↦ neg_add_cancel _
  add_comm := by
    rintro ⟨x⟩ ⟨y⟩; exact goldmanMk_ext R_piece (max x.deg.1 y.deg.1) (max x.deg.2 y.deg.2)
      le_rfl le_rfl (max_le (le_max_right _ _) (le_max_left _ _))
      (max_le (le_max_right _ _) (le_max_left _ _)) fun _ _ ↦ add_comm _ _
noncomputable instance instModuleGoldmanQuotient {M : Type v} [AddCommGroup M] [Module R M] :
    Module R (GoldmanQuotient R_piece M) where
  smul r := Quotient.lift (fun x ↦ goldmanMk R_piece (goldmanSmulPre R_piece r x))
    (fun _ _ hx ↦ Quotient.sound (goldmanSmulPre_congr R_piece r hx))
  one_smul := Quotient.ind fun x ↦ goldmanMk_ext R_piece x.deg.1 x.deg.2
    le_rfl le_rfl le_rfl le_rfl fun u _ ↦ congrArg x.hom (Subtype.ext (mul_one u))
  mul_smul r₁ r₂ := Quotient.ind fun x ↦ goldmanMk_ext R_piece x.deg.1 x.deg.2
    le_rfl le_rfl le_rfl le_rfl fun u _ ↦ congrArg x.hom (Subtype.ext (mul_assoc u r₁ r₂).symm)
  smul_zero _ := goldmanMk_ext R_piece 0 0 le_rfl le_rfl le_rfl le_rfl fun _ _ ↦ rfl
  smul_add _ := Quotient.ind₂ fun x y ↦ goldmanMk_ext R_piece
    (max x.deg.1 y.deg.1) (max x.deg.2 y.deg.2) le_rfl le_rfl le_rfl le_rfl fun _ _ ↦ rfl
  add_smul r₁ r₂ := Quotient.ind fun x ↦ goldmanMk_ext R_piece x.deg.1 x.deg.2 le_rfl le_rfl
    (Nat.max_eq_left le_rfl).le (Nat.max_eq_left le_rfl).le fun u _ ↦
    (congrArg x.hom (Subtype.ext (mul_add u r₁ r₂))).trans (map_add x.hom _ _)
  zero_smul := Quotient.ind fun x ↦ goldmanMk_ext R_piece x.deg.1 x.deg.2 le_rfl le_rfl
    (Nat.zero_le _) (Nat.zero_le _) fun u _ ↦
    (congrArg x.hom (Subtype.ext (mul_zero u))).trans (map_zero x.hom)
/-- Canonical `R`-linear homomorphism `Φ_M : M ⧸ T(M) →ₗ[R] Q(M)` (`main.tex`, Section 3). -/
noncomputable def goldmanQuotientMk (M : Type v) [AddCommGroup M] [Module R M] :
    (M ⧸ torsionSubmodule R_piece M) →ₗ[R] GoldmanQuotient R_piece M where
  toFun y := goldmanMk R_piece { deg := (0, 0), hom :=
    { toFun := fun x ↦ (x : R) • y, map_add' := fun _ _ ↦ add_smul _ _ y,
      map_smul' := fun c x ↦ mul_smul c (x : R) y } }
  map_add' y₁ y₂ :=
    goldmanMk_ext R_piece 0 0 le_rfl le_rfl le_rfl le_rfl fun u _ ↦ smul_add u y₁ y₂
  map_smul' r y :=
    goldmanMk_ext R_piece 0 0 le_rfl le_rfl le_rfl le_rfl fun u _ ↦ (mul_smul u r y).symm
/-- Canonical `R`-linear map `M →ₗ[R] Q(M)` factoring through `M ⧸ T(M)`. -/
noncomputable def goldmanQuotientHom (M : Type v) [AddCommGroup M] [Module R M] :
    M →ₗ[R] GoldmanQuotient R_piece M := (goldmanQuotientMk R_piece M).comp (Submodule.mkQ _)
/-- Key identity: for `x : GoldmanPre R_piece M` and `a : TailPowerIdeal R_piece x.deg`,
`(a : R) • ⟦x⟧ = Φ_M (x.hom a)` in `Q(M)`. -/
theorem smul_mk_goldmanQuotient_eq {M : Type v} [AddCommGroup M] [Module R M]
    (x : GoldmanPre R_piece M) (a : TailPowerIdeal R_piece x.deg) :
    (a : R) • goldmanMk R_piece x = goldmanQuotientMk R_piece M (x.hom a) := by
  refine goldmanMk_ext R_piece x.deg.1 x.deg.2 le_rfl le_rfl (Nat.zero_le _) (Nat.zero_le _)
    fun u hu ↦ ?_; change x.hom ⟨u * (a : R), _⟩ = u • x.hom a
  rw [show (⟨u * (a : R), TwoSidedIdeal.mul_mem_right _ u (a : R) hu⟩ :
    TailPowerIdeal R_piece x.deg) = u • a from Subtype.ext rfl, map_smul]
/-- Over a left Noetherian ring `R`, `Φ_M : M ⧸ T(M) →ₗ[R] Q(M)` is injective (`main.tex`,
Section 3). -/
theorem goldmanQuotientMk_injective [IsNoetherianRing R] (M : Type v) [AddCommGroup M]
    [Module R M] : Function.Injective (goldmanQuotientMk R_piece M) := by
  rw [injective_iff_map_eq_zero]; intro y hy
  rcases Quotient.exact (s := goldmanSetoid R_piece M) hy with ⟨n, t, _, _, _, _, heq⟩
  have hTF := isTorsionFreeModule_quotient_torsionSubmodule (R_piece := R_piece) M
  rw [isTorsionFreeModule_iff] at hTF
  exact hTF y ⟨n, t, fun a ha ↦ LinearMap.congr_fun heq ⟨a, ha⟩⟩
/-- `Q(M) ⧸ LinearMap.range Φ_M` is a torsion `R`-module (`main.tex`, Section 3). -/
theorem isTorsionModule_quotient_range_goldmanQuotientMk (M : Type v) [AddCommGroup M]
    [Module R M] : IsTorsionModule R_piece
      (GoldmanQuotient R_piece M ⧸ LinearMap.range (goldmanQuotientMk R_piece M)) := by
  rw [isTorsionModule_iff]; intro q; obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  induction ξ using Quotient.ind with | _ x =>
  refine ⟨x.deg.1, x.deg.2, fun a ha ↦ ?_⟩
  change a • Submodule.Quotient.mk (goldmanMk R_piece x) = 0
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact ⟨x.hom ⟨a, ha⟩, (smul_mk_goldmanQuotient_eq R_piece x ⟨a, ha⟩).symm⟩
/-- Over a left Noetherian ring `R`, `Q(M)` is `T`-torsion-free (`main.tex`, Section 3). -/
theorem isTorsionFreeModule_goldmanQuotient [IsNoetherianRing R] (M : Type v) [AddCommGroup M]
    [Module R M] : IsTorsionFreeModule R_piece (GoldmanQuotient R_piece M) := by
  rw [isTorsionFreeModule_iff]; intro ξ; induction ξ using Quotient.ind with | _ x =>
  rintro ⟨n₁, t₁, h1⟩; refine goldmanMk_ext R_piece (max x.deg.1 n₁) (max x.deg.2 t₁)
    (le_max_left _ _) (le_max_left _ _) (Nat.zero_le _) (Nat.zero_le _) fun a ha ↦ ?_
  exact goldmanQuotientMk_injective R_piece M
    ((smul_mk_goldmanQuotient_eq R_piece x ⟨a, _⟩).symm.trans
      ((h1 a (tailTwoSidedIdeal_pow_le R_piece (le_max_right _ _) (le_max_right _ _) ha)).trans
        (map_zero _).symm))
/-- Over a left Noetherian ring `R`, `Q(M)` is `T`-injective in `Mod-R` (`main.tex`,
Section 3). -/
theorem isTInjectiveMod_goldmanQuotient [IsNoetherianRing R] (M : Type v) [AddCommGroup M]
    [Module R M] : IsTInjectiveMod.{w} R_piece (GoldmanQuotient R_piece M) := by
  classical
  intro N _ _ N' hTors f; let Q := GoldmanQuotient R_piece M; let P := Σ K : Submodule R N,
    {h : K →ₗ[R] Q // ∃ hle : N' ≤ K, ∀ x : N', h ⟨x.1, hle x.2⟩ = f x}
  let leP : P → P → Prop := fun p₁ p₂ ↦
    ∃ hle : p₁.1 ≤ p₂.1, ∀ x : p₁.1, p₂.2.1 ⟨x.1, hle x.2⟩ = p₁.2.1 x
  have leP_trans : ∀ {p₁ p₂ p₃}, leP p₁ p₂ → leP p₂ p₃ → leP p₁ p₃ :=
    fun ⟨h12, e12⟩ ⟨h23, e23⟩ ↦ ⟨le_trans h12 h23, fun x ↦ (e23 ⟨x.1, h12 x.2⟩).trans (e12 x)⟩
  have hchain : ∀ c : Set P, IsChain leP c → ∃ ub : P, ∀ p ∈ c, leP p ub := by
    intro c hc; by_cases hne : c.Nonempty
    · have hpair : ∀ {a b : N}, a ∈ ⋃ p ∈ c, (p.1 : Set N) → b ∈ ⋃ p ∈ c, (p.1 : Set N) →
          ∃ p ∈ c, a ∈ p.1 ∧ b ∈ p.1 := by
        intro a b ha hb; rcases Set.mem_iUnion₂.mp ha with ⟨pa, hpa, hxa⟩
        rcases Set.mem_iUnion₂.mp hb with ⟨pb, hpb, hxb⟩; rcases eq_or_ne pa pb with rfl | hne_ab
        · exact ⟨pa, hpa, hxa, hxb⟩
        · rcases hc hpa hpb hne_ab with ⟨hle, _⟩ | ⟨hle, _⟩
          · exact ⟨pb, hpb, hle hxa, hxb⟩
          · exact ⟨pa, hpa, hxa, hle hxb⟩
      let K_ub : Submodule R N :=
        { carrier := ⋃ p ∈ c, (p.1 : Set N),
          zero_mem' := by obtain ⟨p₀, hp₀⟩ := hne; exact Set.mem_biUnion hp₀ p₀.1.zero_mem
          add_mem' := fun ha hb ↦ by
            obtain ⟨p, hp, hxa, hxb⟩ := hpair ha hb
            exact Set.mem_biUnion hp (p.1.add_mem hxa hxb)
          smul_mem' := fun r {a} ha ↦ by
            rcases Set.mem_iUnion₂.mp ha with ⟨p, hp, hxa⟩
            exact Set.mem_biUnion hp (p.1.smul_mem r hxa) }
      have hK_le : ∀ p ∈ c, p.1 ≤ K_ub := fun p hp _ hx ↦ Set.mem_biUnion hp hx
      have hN'K : N' ≤ K_ub := by obtain ⟨p₀, hp₀⟩ := hne; exact le_trans p₀.2.2.1 (hK_le p₀ hp₀)
      have hex_val : ∀ x : K_ub, ∃ q : Q, ∀ p ∈ c, ∀ hx : (x : N) ∈ p.1,
          p.2.1 ⟨(x : N), hx⟩ = q := fun x ↦ by
        obtain ⟨p₀, hp₀, hxp₀⟩ := Set.mem_iUnion₂.mp x.2
        refine ⟨p₀.2.1 ⟨(x : N), hxp₀⟩, fun p hp hxp ↦ ?_⟩; rcases eq_or_ne p p₀ with rfl | hne_p
        · rfl
        · rcases hc hp hp₀ hne_p with ⟨_, heq⟩ | ⟨_, heq⟩
          · exact (heq ⟨(x : N), hxp⟩).symm
          · exact heq ⟨(x : N), hxp₀⟩
      choose val hval using hex_val; let h_ub : K_ub →ₗ[R] Q :=
        { toFun := val
          map_add' := fun x y ↦ by
            obtain ⟨p, hp, hxx, hyy⟩ := hpair x.2 y.2
            rw [← hval (x + y) p hp (p.1.add_mem hxx hyy),
              ← hval x p hp hxx, ← hval y p hp hyy, ← map_add]; rfl
          map_smul' := fun r x ↦ by
            rcases Set.mem_iUnion₂.mp x.2 with ⟨p, hp, hxx⟩
            rw [← hval (r • x) p hp (p.1.smul_mem r hxx), ← hval x p hp hxx, ← map_smul]; rfl }
      refine ⟨⟨K_ub, h_ub, hN'K, fun x ↦ ?_⟩,
        fun p hp ↦ ⟨hK_le p hp, fun x ↦ (hval ⟨x.1, hK_le p hp x.2⟩ p hp x.2).symm⟩⟩
      obtain ⟨p₀, hp₀⟩ := hne; change val ⟨x.1, hN'K x.2⟩ = f x
      rw [← hval ⟨x.1, hN'K x.2⟩ p₀ hp₀ (p₀.2.2.1 x.2)]; exact p₀.2.2.2 x
    · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne
      exact ⟨⟨N', f, le_rfl, fun _ ↦ rfl⟩, fun _ hp ↦ absurd hp (Set.notMem_empty _)⟩
  obtain ⟨m_max, hm_max⟩ := exists_maximal_of_chains_bounded hchain leP_trans
  by_cases htop : m_max.1 = ⊤
  · let toTop : N →ₗ[R] m_max.1 :=
      { toFun := fun x ↦ ⟨x, htop ▸ trivial⟩,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact ⟨m_max.2.1.comp toTop, fun x ↦ m_max.2.2.2 x⟩
  · exfalso; obtain ⟨y, hy_not⟩ : ∃ y : N, y ∉ m_max.1 := by
      by_contra! hall; exact htop (Submodule.eq_top_iff'.mpr hall)
    rw [isTorsionModule_iff] at hTors
    rcases hTors (Submodule.Quotient.mk y) with ⟨n₁, t₁, hy_tors⟩
    have hay_mem : ∀ a ∈ TailPowerIdeal R_piece (n₁, t₁), a • y ∈ m_max.1 := fun a ha ↦ by
      have h0 : Submodule.Quotient.mk (p := N') (a • y) = 0 :=
        (Submodule.Quotient.mk_smul N' a y).trans (hy_tors a ha)
      rw [Submodule.Quotient.mk_eq_zero] at h0; exact m_max.2.2.1 h0
    let ψ₀ : TailPowerIdeal R_piece (n₁, t₁) →ₗ[R] Q :=
      { toFun := fun a ↦ m_max.2.1 ⟨(a : R) • y, hay_mem a a.2⟩
        map_add' := fun a b ↦ by rw [← map_add]; congr 1; exact Subtype.ext (add_smul _ _ y)
        map_smul' := fun r a ↦ by
          rw [RingHom.id_apply, ← map_smul]; congr 1; exact Subtype.ext (mul_smul r _ y) }
    let Rng := LinearMap.range (goldmanQuotientMk R_piece M)
    have hq_tors := isTorsionModule_quotient_range_goldmanQuotientMk R_piece M
    rw [isTorsionModule_iff] at hq_tors
    obtain ⟨n₂, t₂, hsub_P⟩ := exists_tailPow_mul_subset_of_isNoetherianRing
      ((tailTwoSidedIdeal R_piece t₁) ^ n₁) ((Rng.toAddSubgroup.comap ψ₀.toAddMonoidHom).map
        (TailPowerIdeal R_piece (n₁, t₁)).subtype.toAddMonoidHom)
      (fun g hg ↦ by
        rcases hq_tors (Submodule.Quotient.mk (ψ₀ ⟨g, hg⟩)) with ⟨n_g, t_g, hb⟩
        refine ⟨n_g, t_g, fun b hbm ↦ ⟨⟨b * g, TwoSidedIdeal.mul_mem_left _ b g hg⟩, ?_, rfl⟩⟩
        have h0 := hb b hbm;
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
        change ψ₀ ⟨b * g, _⟩ ∈ Rng; rwa [show (⟨b * g, TwoSidedIdeal.mul_mem_left _ b g hg⟩ :
          TailPowerIdeal R_piece (n₁, t₁)) = b • ⟨g, hg⟩ from Subtype.ext rfl, map_smul])
    let n₃ := n₂ + n₁; let t₃ := max t₁ t₂
    have hrange_all : ∀ z : TailPowerIdeal R_piece (n₃, t₃), ∃ u, goldmanQuotientMk R_piece M u =
        ψ₀ (TailPowerIdeal.incl R_piece (Nat.le_add_left n₁ n₂) (le_max_left t₁ t₂) z) := by
      rintro ⟨z, hz⟩; have hz_mul : z ∈ (tailTwoSidedIdeal R_piece t₃) ^ (n₂ + n₁) := hz
      rw [pow_add] at hz_mul; rcases hsub_P (TwoSidedIdeal.mul_le_mul
        (tailTwoSidedIdeal_pow_le R_piece (le_max_right t₁ t₂) le_rfl)
        (tailTwoSidedIdeal_pow_le R_piece (le_max_left t₁ t₂) le_rfl) hz_mul) with ⟨u, hu, hue⟩
      have hu_eq : u = TailPowerIdeal.incl R_piece (Nat.le_add_left n₁ n₂) (le_max_left t₁ t₂)
          ⟨z, hz⟩ := Subtype.ext hue; rw [← hu_eq]; exact hu
    choose φ_fun hspec using hrange_all
    let φ : TailPowerIdeal R_piece (n₃, t₃) →ₗ[R] (M ⧸ torsionSubmodule R_piece M) := {
      toFun := φ_fun
      map_add' := fun z₁ z₂ ↦ goldmanQuotientMk_injective R_piece M
        ((map_add _ _ _).trans ((congrArg₂ (· + ·) (hspec z₁) (hspec z₂)).trans
          ((map_add ψ₀ _ _).symm.trans (hspec (z₁ + z₂)).symm))).symm
      map_smul' := fun r z ↦ goldmanQuotientMk_injective R_piece M
        ((map_smul _ r _).trans ((congrArg (r • ·) (hspec z)).trans
          ((map_smul ψ₀ r _).symm.trans (hspec (r • z)).symm))).symm }
    let d₃ : GoldmanPre R_piece M := ⟨(n₃, t₃), φ⟩; let ξ_y : Q := goldmanMk R_piece d₃
    have hcompat_diff : ∀ (k₁ k₂ : m_max.1) (r₁ r₂ : R), (r₁ - r₂) • y = (k₂ : N) - (k₁ : N) →
        m_max.2.1 k₁ + r₁ • ξ_y = m_max.2.1 k₂ + r₂ • ξ_y := by
      intro k₁ k₂ r₁ r₂ heq
      have hmem : (r₁ - r₂) • y ∈ m_max.1 := by rw [heq]; exact sub_mem k₂.2 k₁.2
      have hc : (r₁ - r₂) • ξ_y = m_max.2.1 ⟨(r₁ - r₂) • y, hmem⟩ := by
        rw [← sub_eq_zero]; have hTF := isTorsionFreeModule_goldmanQuotient R_piece M
        rw [isTorsionFreeModule_iff] at hTF; refine hTF _ ⟨n₃, t₃, fun z hz ↦ ?_⟩
        have hzr := TwoSidedIdeal.mul_mem_right _ z (r₁ - r₂) hz; rw [smul_sub, ← mul_smul]
        have hsm := smul_mk_goldmanQuotient_eq R_piece d₃ ⟨z * (r₁ - r₂), hzr⟩
        change (z * (r₁ - r₂)) • ξ_y = goldmanQuotientMk R_piece M (φ_fun ⟨z * (r₁ - r₂), hzr⟩)
          at hsm; rw [hsm, hspec ⟨z * (r₁ - r₂), hzr⟩]
        change m_max.2.1 ⟨(z * (r₁ - r₂)) • y, hay_mem _
            (tailTwoSidedIdeal_pow_le R_piece (le_max_left t₁ t₂) (Nat.le_add_left n₁ n₂) hzr)⟩ -
          z • m_max.2.1 ⟨(r₁ - r₂) • y, hmem⟩ = 0; rw [show (⟨(z * (r₁ - r₂)) • y, hay_mem _
            (tailTwoSidedIdeal_pow_le R_piece (le_max_left t₁ t₂) (Nat.le_add_left n₁ n₂) hzr)⟩ :
            m_max.1) = z • ⟨(r₁ - r₂) • y, hmem⟩ from Subtype.ext (mul_smul z _ y),
          map_smul, sub_self]
      rw [show (⟨(r₁ - r₂) • y, hmem⟩ : m_max.1) = k₂ - k₁ from Subtype.ext heq,
        map_sub, sub_smul] at hc
      calc m_max.2.1 k₁ + r₁ • ξ_y = m_max.2.1 k₁ + ((r₁ • ξ_y - r₂ • ξ_y) + r₂ • ξ_y) := by abel
        _ = m_max.2.1 k₁ + ((m_max.2.1 k₂ - m_max.2.1 k₁) + r₂ • ξ_y) := by rw [hc]
        _ = m_max.2.1 k₂ + r₂ • ξ_y := by abel
    let K' : Submodule R N := m_max.1 ⊔ Submodule.span R {y}
    have hex_kr : ∀ x : K', ∃ (k : m_max.1) (r : R), (x : N) = (k : N) + r • y := by
      rintro ⟨x, hx⟩; rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
      rcases Submodule.mem_span_singleton.mp hv with ⟨r, rfl⟩; exact ⟨⟨u, hu⟩, r, rfl⟩
    choose k_of r_of hkr_eq using hex_kr; let h' : K' →ₗ[R] Q :=
      { toFun := fun x ↦ m_max.2.1 (k_of x) + r_of x • ξ_y
        map_add' := fun x₁ x₂ ↦ (hcompat_diff (k_of (x₁ + x₂)) (k_of x₁ + k_of x₂)
          (r_of (x₁ + x₂)) (r_of x₁ + r_of x₂) (by
            have hsum := (hkr_eq (x₁ + x₂)).symm.trans (congrArg₂ (· + ·) (hkr_eq x₁) (hkr_eq x₂))
            simp only [Submodule.coe_add, add_smul, sub_smul] at hsum ⊢
            refine sub_eq_sub_iff_add_eq_add.mpr ?_
            calc r_of (x₁ + x₂) • y + (k_of (x₁ + x₂) : N)
                = (k_of x₁ : N) + r_of x₁ • y + ((k_of x₂ : N) + r_of x₂ • y) :=
                  (add_comm _ _).trans hsum
              _ = (k_of x₁ : N) + (k_of x₂ : N) + (r_of x₁ • y + r_of x₂ • y) := by abel)).trans
          (by simp [add_smul]; abel_nf)
        map_smul' := fun c x ↦ (hcompat_diff (k_of (c • x)) (c • k_of x) (r_of (c • x))
          (c * r_of x) (by
            have hsc := (hkr_eq (c • x)).symm.trans (congrArg (c • ·) (hkr_eq x))
            simp only [SetLike.val_smul, smul_add, ← mul_smul, sub_smul] at hsc ⊢
            exact sub_eq_sub_iff_add_eq_add.mpr ((add_comm _ _).trans hsc))).trans
          (by simp [mul_smul]) }
    have h'_ext_m : ∀ k : m_max.1, h' ⟨k.1, Submodule.mem_sup_left k.2⟩ = m_max.2.1 k := by
      intro k; let x : K' := ⟨k.1, Submodule.mem_sup_left k.2⟩
      refine (hcompat_diff (k_of x) k (r_of x) 0 ?_).trans (by simp)
      have hk := hkr_eq x; rw [sub_zero, hk, add_sub_cancel_left]
    exact hy_not ((hm_max ⟨K', h', le_trans m_max.2.2.1 le_sup_left, fun x ↦
      (h'_ext_m ⟨x.1, m_max.2.2.1 x.2⟩).trans (m_max.2.2.2 x)⟩
      ⟨le_sup_left, h'_ext_m⟩).1 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)))
/-- Over a left Noetherian ring `R`, Goldman's module of quotients `Q(M)` is `T`-closed in
`Mod-R` (`main.tex`, Section 3). -/
theorem isTClosedMod_goldmanQuotient [IsNoetherianRing R] (M : Type v) [AddCommGroup M]
    [Module R M] : IsTClosedMod.{w} R_piece (GoldmanQuotient R_piece M) :=
  isTClosedMod_of_torsionFree_and_isTInjectiveMod R_piece
    (isTorsionFreeModule_goldmanQuotient R_piece M)
    (isTInjectiveMod_goldmanQuotient.{w} R_piece M)
/-- Universal extension property of `Q(M)` in `Mod-R`: any `R`-linear map `f : N' →ₗ[R] Q(M)`
from a submodule `N'` of `N` with `N ⧸ N'` torsion extends to `N →ₗ[R] Q(M)`. -/
theorem goldmanQuotient_extend [IsNoetherianRing R] (M : Type v) [AddCommGroup M] [Module R M]
    {N : Type w} [AddCommGroup N] [Module R N] (N' : Submodule R N)
    (hTors : IsTorsionModule R_piece (N ⧸ N')) (f : N' →ₗ[R] GoldmanQuotient R_piece M) :
    ∃ g : N →ₗ[R] GoldmanQuotient R_piece M, ∀ x : N', g x = f x :=
  isTInjectiveMod_goldmanQuotient.{w} R_piece M N N' hTors f
/-- Uniqueness of extensions into `Q(M)` along `T`-torsion quotients. -/
theorem goldmanQuotient_unique [IsNoetherianRing R] (M : Type v) [AddCommGroup M] [Module R M]
    {N : Type w} [AddCommGroup N] [Module R N] (N' : Submodule R N)
    (hTors : IsTorsionModule R_piece (N ⧸ N'))
    {g₁ g₂ : N →ₗ[R] GoldmanQuotient R_piece M} (heq : ∀ x : N', g₁ x = g₂ x) : g₁ = g₂ :=
  (isTClosedMod_goldmanQuotient.{w} R_piece M N N' hTors (g₁.comp N'.subtype)).unique
    (fun _ ↦ rfl) (fun x ↦ (heq x).symm)
/-! ### 4. Semi-graduation on `Q(M)` and `T`-closedness in `LSG-R` (Proposition 3.9) -/
/-- The induced `k`-th homogeneous piece of `LinearMap.range Φ_M` in `Q(M)`. -/
noncomputable def goldmanImagePiece {M : Type v} [AddCommGroup M] [Module R M]
    (M_piece : ℤ → AddSubgroup M) (k : ℤ) : AddSubgroup (GoldmanQuotient R_piece M) :=
  (quotientPiece M_piece (torsionSubmodule R_piece M) k).map
    (goldmanQuotientMk R_piece M).toAddMonoidHom
/-- Semi-graduation `(Q(M))_k` on Goldman's module of quotients for an `LSG` module `M`
(`main.tex`, Section 3). -/
def goldmanQuotientPiece {M : Type v} [AddCommGroup M] [Module R M]
    (M_piece : ℤ → AddSubgroup M) (k : ℤ) : AddSubgroup (GoldmanQuotient R_piece M) where
  carrier := {ξ : GoldmanQuotient R_piece M | ∃ n t : ℕ,
    (∀ a ∈ (tailTwoSidedIdeal R_piece t) ^ n,
      a • ξ ∈ LinearMap.range (goldmanQuotientMk R_piece M)) ∧
    ∀ (d : ℤ) (s : R), s ∈ (tailTwoSidedIdeal R_piece t) ^ n → s ∈ strictRightPiece R_piece d →
      s • ξ ∈ goldmanImagePiece R_piece M_piece (k + d)}
  zero_mem' := ⟨0, 0, fun _ _ ↦ by rw [smul_zero]; exact zero_mem _,
    fun _ _ _ _ ↦ by rw [smul_zero]; exact zero_mem _⟩
  add_mem' := by
    rintro ξ₁ ξ₂ ⟨n₁, t₁, h1a, h1s⟩ ⟨n₂, t₂, h2a, h2s⟩
    refine ⟨max n₁ n₂, max t₁ t₂, fun a ha ↦ ?_, fun d s hs hsd ↦ ?_⟩
    · rw [smul_add]; exact add_mem
        (h1a a (tailTwoSidedIdeal_pow_le R_piece (le_max_left _ _) (le_max_left _ _) ha))
        (h2a a (tailTwoSidedIdeal_pow_le R_piece (le_max_right _ _) (le_max_right _ _) ha))
    · rw [smul_add]; exact add_mem
        (h1s d s (tailTwoSidedIdeal_pow_le R_piece (le_max_left _ _) (le_max_left _ _) hs) hsd)
        (h2s d s (tailTwoSidedIdeal_pow_le R_piece (le_max_right _ _) (le_max_right _ _) hs) hsd)
  neg_mem' := by
    rintro ξ ⟨n, t, ha, hs⟩; exact ⟨n, t, fun a ha' ↦ by rw [smul_neg]; exact neg_mem (ha a ha'),
      fun d s hs' hsd ↦ by rw [smul_neg]; exact neg_mem (hs d s hs' hsd)⟩
@[simp]
theorem mem_goldmanQuotientPiece {M : Type v} [AddCommGroup M] [Module R M]
    (M_piece : ℤ → AddSubgroup M) (k : ℤ)
    (ξ : GoldmanQuotient R_piece M) : ξ ∈ goldmanQuotientPiece R_piece M_piece k ↔ ∃ n t : ℕ,
      (∀ a ∈ (tailTwoSidedIdeal R_piece t) ^ n,
        a • ξ ∈ LinearMap.range (goldmanQuotientMk R_piece M)) ∧
      ∀ (d : ℤ) (s : R), s ∈ (tailTwoSidedIdeal R_piece t) ^ n →
        s ∈ strictRightPiece R_piece d →
        s • ξ ∈ goldmanImagePiece R_piece M_piece (k + d) := Iff.rfl
/-- The canonical embedding `Φ_M : M ⧸ T(M) →ₗ[R] Q(M)` is homogeneous (`main.tex`, Section 3). -/
theorem isHomogeneousLinearMap_goldmanQuotientMk {M : Type v} [AddCommGroup M] [Module R M]
    {M_piece : ℤ → AddSubgroup M} (hM : IsLSGModule R_piece M_piece) :
    IsHomogeneousLinearMap (quotientPiece M_piece (torsionSubmodule R_piece M))
      (goldmanQuotientPiece R_piece M_piece) (goldmanQuotientMk R_piece M) := by
  rintro k _ ⟨m, hm, rfl⟩; refine ⟨0, 0, fun a _ ↦ ?_, fun d s _ hsd ↦ ?_⟩
  · rw [← map_smul]; exact ⟨_, rfl⟩
  · rw [← map_smul]; change goldmanQuotientMk R_piece M (s • Submodule.Quotient.mk m) ∈
      goldmanImagePiece R_piece M_piece (k + d)
    rw [← Submodule.Quotient.mk_smul]; exact ⟨Submodule.Quotient.mk (s • m),
      ⟨s • m, by rw [add_comm]; exact hM.2 d k s hsd m hm, rfl⟩, rfl⟩
section OreHelpers
variable {S : Submonoid R} [OreLocalization.OreSet S] {N : Type*} [AddCommGroup N] [Module R N]
private lemma smul_oreDiv_one (r : R) (x : N) :
    r • ((x /ₒ (1 : S)) : OreLocalization S N) = (r • x) /ₒ (1 : S) := by
  rw [← OreLocalization.smul_one_oreDiv_one_smul]; simp
private lemma denom_smul_oreDiv (x : N) (y : S) :
    (y : R) • ((x /ₒ y) : OreLocalization S N) = x /ₒ (1 : S) := by
  rw [← OreLocalization.smul_one_oreDiv_one_smul,
    OreLocalization.oreDiv_smul_char ((y : R) • (1 : R)) x (1 : S) y (1 : R) 1 (by simp),
    one_smul, one_mul]
private lemma ore_cancel_smul (v : S) {q₁ q₂ : OreLocalization S N}
    (h : (v : R) • q₁ = (v : R) • q₂) : q₁ = q₂ := by
  have hv_one : (((v : R) /ₒ v) : OreLocalization S R) = ((1 : R) /ₒ (1 : S)) :=
    OreLocalization.oreDiv_eq_iff.mpr ⟨v, 1, by simp [Submonoid.smul_def], by simp⟩
  have h1 : (((1 : R) /ₒ v) : OreLocalization S R) * ((v : R) /ₒ (1 : S)) =
      ((1 : R) /ₒ (1 : S)) := by
    rw [OreLocalization.oreDiv_mul_char (1 : R) (v : R) v (1 : S) (1 : R) (1 : S) (by simp),
      one_mul, one_mul, hv_one]
  have hone_smul : ∀ q : OreLocalization S N,
      (((1 : R) /ₒ (1 : S)) : OreLocalization S R) • q = q := fun q ↦ by
    have h11 : ((1 : R) /ₒ (1 : S) : OreLocalization S R) = (((1 : R) • (1 : R)) /ₒ (1 : S)) := by
      rw [one_smul]
    rw [h11, OreLocalization.smul_one_oreDiv_one_smul (1 : R) q, one_smul]
  have h2 := congrArg (fun q : OreLocalization S N ↦ (((1 : R) /ₒ v) : OreLocalization S R) • q) h
  rwa [← OreLocalization.smul_one_oreDiv_one_smul (v : R) q₁, smul_eq_mul, mul_one, ← mul_smul,
    h1, hone_smul q₁, ← OreLocalization.smul_one_oreDiv_one_smul (v : R) q₂, smul_eq_mul, mul_one,
    ← mul_smul, h1, hone_smul q₂] at h2
private lemma oreDiv_one_eq_zero_iff (x : N) :
    ((x /ₒ (1 : S)) : OreLocalization S N) = 0 ↔ x ∈ oreTorsionSubmodule S N := by
  rw [← OreLocalization.zero_oreDiv (S := S) (1 : S), OreLocalization.oreDiv_eq_iff]
  refine ⟨fun ⟨u, v, h0, huv⟩ ↦ ⟨(u : R), u.2, ?_⟩,
    fun ⟨s, hs, h0⟩ ↦ ⟨⟨s, hs⟩, s, by rw [smul_zero]; exact h0.symm, by simp⟩⟩
  simp only [OneMemClass.coe_one, mul_one] at huv; rw [smul_zero, ← huv] at h0; exact h0.symm
private lemma finset_sum_oreDiv_one {ι : Type*} (s : Finset ι) (c : ι → R) (z : ι → N) :
    ((∑ i ∈ s, c i • z i) /ₒ (1 : S) : OreLocalization S N) =
      ∑ i ∈ s, c i • ((z i /ₒ (1 : S)) : OreLocalization S N) := by classical
  induction s using Finset.induction_on with
  | empty => simp [OreLocalization.zero_oreDiv]
  | insert a F ha ih =>
    simp [Finset.sum_insert ha, ← OreLocalization.add_oreDiv, smul_oreDiv_one, ih]
end OreHelpers
private lemma mem_span_range_iff_exists_sum {n : ℕ} (y : Fin n → R) (s : R) :
    s ∈ Ideal.span (Set.range y) ↔ ∃ c : Fin n → R, ∑ i : Fin n, c i * y i = s := by
  refine ⟨fun hs ↦ ?_, fun ⟨c, hc⟩ ↦
    hc ▸ sum_mem fun i _ ↦ Ideal.mul_mem_left _ (c i) (Ideal.subset_span ⟨i, rfl⟩)⟩
  induction hs using Submodule.span_induction with
  | mem x hx => rcases hx with ⟨i, rfl⟩; exact ⟨fun j ↦ if j = i then 1 else 0, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add u v _ _ ihu ihv =>
    rcases ihu with ⟨c₁, rfl⟩; rcases ihv with ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, by simp [add_mul, Finset.sum_add_distrib]⟩
  | smul r u _ ihu =>
    rcases ihu with ⟨c, rfl⟩; exact ⟨fun i ↦ r * c i, by simp [mul_assoc, Finset.mul_sum]⟩
private lemma isTorsionModule_quotient_ideal_of_tailPow_le {J : Ideal R} {t m : ℕ}
    (hsub : (((tailTwoSidedIdeal R_piece t) ^ m : TwoSidedIdeal R) : Set R) ⊆ (J : Set R)) :
    IsTorsionModule R_piece (R ⧸ J) := by
  rw [isTorsionModule_iff]; intro q; obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective J q
  refine ⟨m, t, fun a ha ↦ ?_⟩; rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact hsub (TwoSidedIdeal.mul_mem_right _ a r ha)
private lemma degree_eq_of_mem_piece_of_ne_zero {a b : ℤ} {w : R}
    (ha : w ∈ R_piece a) (hb : w ∈ R_piece b) (hw : w ≠ 0) : a = b := by
  by_contra! hab; have h0 := DirectSum.decompose_of_mem_ne R_piece ha hab
  rw [DirectSum.decompose_of_mem_same R_piece hb] at h0; exact hw h0
omit [DirectSum.Decomposition R_piece] in
private lemma decompose_finsetSum_single {N : Type*} [AddCommGroup N]
    {P : ℤ → AddSubgroup N} [DirectSum.Decomposition P] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (idx : ι → ℤ) (hinj : Function.Injective idx)
    (f : ι → N) (hf : ∀ i ∈ s, f i ∈ P (idx i)) (i₀ : ι) :
    (DirectSum.decompose P (∑ i ∈ s, f i) (idx i₀) : N) = if i₀ ∈ s then f i₀ else 0 := by
  rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  split_ifs with hi₀
  · rw [Finset.sum_eq_single i₀
      (fun i hi hne ↦ DirectSum.decompose_of_mem_ne P (hf i hi) (fun h ↦ hne (hinj h)))
      (fun hnot ↦ absurd hi₀ hnot), DirectSum.decompose_of_mem_same P (hf i₀ hi₀)]
  · exact Finset.sum_eq_zero fun i hi ↦
      DirectSum.decompose_of_mem_ne P (hf i hi) (fun h ↦ hi₀ ((hinj h) ▸ hi))
omit [DirectSum.Decomposition R_piece] in
private lemma smul_decompose_component_of_strictRight {N : Type*} [AddCommGroup N] [Module R N]
    (N_piece : ℤ → AddSubgroup N) [DirectSum.Decomposition N_piece]
    (hN : IsLSGModule R_piece N_piece) {m : ℤ} {r : R} (hr : r ∈ strictRightPiece R_piece m)
    (x : N) (l : ℤ) : (DirectSum.decompose N_piece (r • x) (m + l) : N) =
      r • (DirectSum.decompose N_piece x l : N) := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose N_piece x, Finset.smul_sum]
  rw [decompose_finsetSum_single _ (fun i ↦ m + i) (fun _ _ h ↦ add_left_cancel h) _
    (fun i _ ↦ hN.2 m i r hr _ (DirectSum.decompose N_piece x i).2) l]; split_ifs with hl
  · rfl
  · rw [show (DirectSum.decompose N_piece x l : N) = 0 from congrArg Subtype.val
      (DFinsupp.notMem_support_iff (f := DirectSum.decompose N_piece x).mp hl), smul_zero]
private lemma eq_zero_of_isTorsionFree_of_forall_ore {num : ℕ} (S : Fin num → Submonoid R)
    (hCov : ∀ x : ∀ i, S i, ∃ t m : ℕ,
      (((tailTwoSidedIdeal R_piece t) ^ m : TwoSidedIdeal R) : Set R) ⊆
        (Ideal.span (Set.range fun i ↦ (x i : R)) : Set R))
    {N : Type*} [AddCommGroup N] [Module R N] (hTF : IsTorsionFreeModule R_piece N)
    {x : N} (hx : ∀ i : Fin num, ∃ s ∈ S i, s • x = 0) : x = 0 := by
  choose s hs hsx using hx; obtain ⟨t, k, hsub⟩ := hCov fun i ↦ ⟨s i, hs i⟩
  rw [isTorsionFreeModule_iff] at hTF; refine hTF x ⟨k, t, fun a ha ↦ ?_⟩
  have haspan : a ∈ Ideal.span (Set.range fun i ↦ s i) := hsub ha; clear ha
  induction haspan using Submodule.span_induction with
  | mem y hy => rcases hy with ⟨i, rfl⟩; exact hsx i
  | zero => exact zero_smul R x
  | add u v _ _ ihu ihv => rw [add_smul, ihu, ihv, add_zero]
  | smul c u _ ihu => rw [smul_eq_mul, mul_smul, ihu, smul_zero]
private lemma directSum_of_eq_zero_of_finsetSum_eq_zero {N : Type*} [AddCommGroup N]
    {P : ℤ → AddSubgroup N} {ι : Type*} (s : Finset ι)
    (idx : ι → ℤ) (hinj : Function.Injective idx) (f : ∀ i : ι, P (idx i))
    (hsum : (∑ i ∈ s, DirectSum.of (fun r : ℤ ↦ P r) (idx i) (f i)) = 0)
    {i₀ : ι} (hi₀ : i₀ ∈ s) : (f i₀ : N) = 0 := by
  classical
  have hcomp : ((∑ i ∈ s, DirectSum.of (fun r : ℤ ↦ P r) (idx i) (f i)) (idx i₀) : N) = 0 := by
    rw [hsum]; rfl
  rwa [DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_eq_single i₀ (fun i _ hne ↦ by
        rw [DirectSum.of_eq_of_ne (β := fun r : ℤ ↦ P r) (idx i) (idx i₀) (f i)
          (fun h ↦ hne (hinj h.symm)), ZeroMemClass.coe_zero])
      (fun hnot ↦ absurd hi₀ hnot), DirectSum.of_eq_same] at hcomp
private lemma oreDiv_one_decompose_component
    (hR : IsSemiGradedRing R_piece) {S : Submonoid R} [OreLocalization.OreSet S]
    (hS : IsGoodLeftOreSet R_piece S) {N : Type*} [AddCommGroup N] [Module R N]
    {N_piece : ℤ → AddSubgroup N} [DirectSum.Decomposition N_piece]
    (hN : IsLSGModule R_piece N_piece) (w : N) (r : ℤ) :
    let _ : DirectSum.Decomposition (oreLocModulePiece R_piece N_piece S) :=
      oreLocModuleDecomposition hR hS hN
    (DirectSum.decompose (oreLocModulePiece R_piece N_piece S)
      ((w /ₒ (1 : S)) : OreLocalization S N) r : OreLocalization S N) =
      ((DirectSum.decompose N_piece w r : N) /ₒ (1 : S)) := by
  classical
  let _ : DirectSum.Decomposition (oreLocModulePiece R_piece N_piece S) :=
    oreLocModuleDecomposition hR hS hN
  have hw_sum : ((w /ₒ (1 : S)) : OreLocalization S N) =
      ∑ l ∈ (DirectSum.decompose N_piece w).support,
        (((DirectSum.decompose N_piece w l : N) /ₒ (1 : S)) : OreLocalization S N) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose N_piece w]
    simpa only [one_smul] using finset_sum_oreDiv_one (DirectSum.decompose N_piece w).support
      (fun _ ↦ (1 : R)) (fun l ↦ (DirectSum.decompose N_piece w l : N))
  rw [hw_sum]
  refine (decompose_finsetSum_single (P := oreLocModulePiece R_piece N_piece S) _ id
    Function.injective_id _ (fun l _ ↦
    AddSubgroup.subset_closure ⟨l, 0, (DirectSum.decompose N_piece w l : N), 1,
      (DirectSum.decompose N_piece w l).2, one_mem_strictTwoSidedPiece_zero hR,
      sub_zero l, rfl⟩) r).trans ?_; split_ifs with hr
  · rfl
  · rw [show (DirectSum.decompose N_piece w r : N) = 0 from congrArg Subtype.val
      (DFinsupp.notMem_support_iff (f := DirectSum.decompose N_piece w).mp hr),
      OreLocalization.zero_oreDiv (1 : S)]
/-- Internal direct-sum decomposition of Goldman's module of quotients `Q(M)` over a schematic
semi-graded ring (`[CR22, Thm. 4.11]`, `main.tex`, Section 3). -/
theorem goldmanQuotientIsInternal (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) {M : Type v} [AddCommGroup M] [Module R M]
    {M_piece : ℤ → AddSubgroup M} [DirectSum.Decomposition M_piece]
    (hM : IsLSGModule R_piece M_piece) :
    DirectSum.IsInternal (goldmanQuotientPiece R_piece M_piece) := by
  classical
  let _ := hSchem.isNoetherianRing
  obtain ⟨num, S, hOre, hGood, hNonTriv, hCov⟩ := hSchem.exists_covering
  let T := torsionSubmodule R_piece M; let Mbar := M ⧸ T
  let Mbar_piece := quotientPiece M_piece T; let _ : DirectSum.Decomposition Mbar_piece :=
    quotientDecomposition M_piece (isSemiGradedSubmodule_torsionSubmodule hR hSchem hM)
  have hMbar_lsg : IsLSGModule R_piece Mbar_piece := isLSGModule_quotient_torsionSubmodule hM
  let Φ := goldmanQuotientMk R_piece M; have hΦ_inj := goldmanQuotientMk_injective R_piece M
  have hiInf_Mbar : ∀ w : Mbar,
      (∀ j : Fin num, let _ := hOre j; ((w /ₒ (1 : S j)) : OreLocalization (S j) Mbar) = 0) →
        w = 0 := fun w hw ↦ eq_zero_of_isTorsionFree_of_forall_ore R_piece S hCov
    (isTorsionFreeModule_quotient_torsionSubmodule M)
    fun j ↦ let _ := hOre j; (oreDiv_one_eq_zero_iff w).mp (hw j)
  refine ⟨fun d₁ d₂ hd ↦ ?_, fun ξ ↦ ?_⟩
  · suffices h0 : ∀ d : ⨁ k : ℤ, goldmanQuotientPiece R_piece M_piece k,
        DirectSum.coeAddMonoidHom (goldmanQuotientPiece R_piece M_piece) d = 0 → d = 0 from
      sub_eq_zero.mp (h0 (d₁ - d₂) (by rw [map_sub, hd, sub_self]))
    intro d hd0; ext k : 1; apply Subtype.ext; rw [DFinsupp.zero_apply, ZeroMemClass.coe_zero]
    refine eq_zero_of_isTorsionFree_of_forall_ore R_piece S hCov
      (isTorsionFreeModule_goldmanQuotient R_piece M) fun i ↦ ?_; let _ := hOre i
    by_cases hk : k ∈ d.support
    · choose n_j t_j _ h_j using fun j : d.support ↦ (d j.1).2
      obtain ⟨y, D, hyD, hyPow⟩ := exists_mem_ore_and_tailPow hR (hGood i) (hNonTriv i)
        (d.support.attach.sup n_j) (d.support.attach.sup t_j)
      choose b hb_mem hb_eq0 using fun j (hj : j ∈ d.support) ↦ h_j ⟨j, hj⟩ D (y : R)
        (tailTwoSidedIdeal_pow_le R_piece
          (Finset.le_sup (f := t_j) (Finset.mem_attach d.support ⟨j, hj⟩))
          (Finset.le_sup (f := n_j) (Finset.mem_attach d.support ⟨j, hj⟩)) hyPow) hyD.1
      have hb_eq : ∀ j (hj : j ∈ d.support), Φ (b j hj) = (y : R) • (d j : _) := hb_eq0
      have hg0 : (∑ j ∈ d.support.attach,
          DirectSum.of (fun r : ℤ ↦ Mbar_piece r) (j.1 + D) ⟨b j.1 j.2, hb_mem j.1 j.2⟩) = 0 :=
  (DirectSum.Decomposition.isInternal Mbar_piece).injective (hΦ_inj (by
          simp only [map_sum, DirectSum.coeAddMonoidHom_of]
          have hsum_eq : ∑ j ∈ d.support.attach, Φ (b j.1 j.2) =
              (y : R) • DirectSum.coeAddMonoidHom (goldmanQuotientPiece R_piece M_piece) d := by
            rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, Finset.smul_sum,
              ← Finset.sum_attach d.support (fun x ↦ (y : R) • (d x : GoldmanQuotient R_piece M))]
            exact Finset.sum_congr rfl fun j _ ↦ hb_eq j.1 j.2
          rw [hsum_eq, hd0, smul_zero]; exact (map_zero _).symm))
      have hbk0 : b k hk = 0 := directSum_of_eq_zero_of_finsetSum_eq_zero d.support.attach
        (fun j : d.support ↦ j.1 + D) (fun _ _ h ↦ Subtype.ext (add_right_cancel h))
        (fun j ↦ ⟨b j.1 j.2, hb_mem j.1 j.2⟩) hg0 (Finset.mem_attach d.support ⟨k, hk⟩)
      exact ⟨(y : R), y.2, by rw [← hb_eq k hk, hbk0, map_zero]⟩
    · exact ⟨1, (S i).one_mem, by rw [DFinsupp.notMem_support_iff (f := d).mp hk]; simp⟩
  · have hq_tors := isTorsionModule_quotient_range_goldmanQuotientMk R_piece M
    rw [isTorsionModule_iff] at hq_tors
    rcases hq_tors (Submodule.Quotient.mk ξ) with ⟨n₀, t₀, hξt⟩
    have hξ_mem : ∀ a ∈ (tailTwoSidedIdeal R_piece t₀) ^ n₀, a • ξ ∈ LinearMap.range Φ :=
      fun a ha ↦ by
        have h0 := hξt a ha;
        rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
    choose y D hyD hyPow using fun i : Fin num ↦
      let _ := hOre i; exists_mem_ore_and_tailPow hR (hGood i) (hNonTriv i) n₀ t₀
    choose b hb_eq using fun i : Fin num ↦ hξ_mem (y i : R) (hyPow i)
    let z : Fin num → ℤ → Mbar :=
      fun i k ↦ (DirectSum.decompose Mbar_piece (b i) (k + D i) : Mbar)
    have hcompat : ∀ (i j : Fin num) (k : ℤ),
        let _ := hOre j; ((z i k /ₒ (1 : S j)) : OreLocalization (S j) Mbar) =
          (y i : R) • ((z j k /ₒ y j) : OreLocalization (S j) Mbar) := by
      intro i j k; let _ := hOre j
      obtain ⟨u, hu, v, hv, huv⟩ := (hGood j).2.1 (y j) (y j).2 (y i : R)
        (Set.mem_iUnion.mpr ⟨D i, (hyD i).1⟩)
      rcases Set.mem_iUnion.mp hu with ⟨m, hum⟩
      rcases Set.mem_iUnion.mp ((hGood j).1 hv) with ⟨e, hve⟩
      have hub_eq : u • b j = v • b i := hΦ_inj (by
        rw [map_smul, map_smul, hb_eq j, hb_eq i, ← mul_smul, ← mul_smul, huv])
      apply ore_cancel_smul ⟨v, hv⟩; by_cases hzero : v * (y i : R) = 0
      · have hvbi0 : v • b i = 0 := hΦ_inj (by
          rw [map_smul, hb_eq i, ← mul_smul, hzero, zero_smul]; exact (map_zero Φ).symm)
        have h1 := congrArg
          (fun w : Mbar ↦ (DirectSum.decompose Mbar_piece w (e + (k + D i)) : Mbar)) hvbi0
        rw [smul_decompose_component_of_strictRight R_piece Mbar_piece hMbar_lsg hve.1
          (b i) (k + D i)] at h1
        have hdec0 : (DirectSum.decompose Mbar_piece (0 : Mbar) (e + (k + D i)) : Mbar) = 0 := by
          simp
        change v • ((z i k /ₒ (1 : S j)) : OreLocalization (S j) Mbar) =
          v • ((y i : R) • ((z j k /ₒ y j) : OreLocalization (S j) Mbar))
        rw [smul_oreDiv_one, h1, hdec0, OreLocalization.zero_oreDiv (S := S j) (1 : S j),
          ← mul_smul, hzero, zero_smul]
      · have hdeg : m + D j = e + D i := degree_eq_of_mem_piece_of_ne_zero R_piece
          (huv ▸ hum.2 (D j) _ (hyD j).1.1) (hve.1.2 (D i) _ (hyD i).1.1) hzero
        have h1 := congrArg
          (fun w : Mbar ↦ (DirectSum.decompose Mbar_piece w (m + (k + D j)) : Mbar)) hub_eq
        rw [smul_decompose_component_of_strictRight R_piece Mbar_piece hMbar_lsg hum
            (b j) (k + D j), show m + (k + D j) = e + (k + D i) by omega,
          smul_decompose_component_of_strictRight R_piece Mbar_piece hMbar_lsg hve.1
            (b i) (k + D i)] at h1
        rw [smul_oreDiv_one, ← h1, ← smul_oreDiv_one, ← denom_smul_oreDiv, ← mul_smul,
          ← mul_smul, huv]
    let K_fin : Finset ℤ := Finset.univ.biUnion fun i : Fin num ↦
      (DirectSum.decompose Mbar_piece (b i)).support.image (· - D i)
    have hsum_z : ∀ i : Fin num, ∑ k ∈ K_fin, z i k = b i := fun i ↦ by
      rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem _ (Finset.mem_univ i))
            (fun k _ hnot ↦ congrArg Subtype.val
              (DFinsupp.notMem_support_iff (f := DirectSum.decompose Mbar_piece (b i)).mp
                fun hk_s ↦ hnot (Finset.mem_image.mpr
                  ⟨k + D i, hk_s, add_sub_cancel_right k (D i)⟩))),
        Finset.sum_image (fun a _ b _ h ↦ by omega)]
      convert DirectSum.sum_support_decompose Mbar_piece (b i) using 2 with d
      dsimp only [z]; rw [sub_add_cancel]
    obtain ⟨t', m', hsub_cov⟩ := hCov y
    let J : Ideal R := Ideal.span (Set.range fun i : Fin num ↦ (y i : R))
    have hex_ξ : ∀ k : ℤ, ∃ ξ_k : GoldmanQuotient R_piece M,
        ξ_k ∈ goldmanQuotientPiece R_piece M_piece k ∧
        ∀ i : Fin num, (y i : R) • ξ_k = Φ (z i k) := fun k ↦ by
      have hwell : ∀ (c : Fin num → R), ∑ i : Fin num, c i * (y i : R) = 0 →
          ∑ i : Fin num, c i • z i k = 0 := fun c hc0 ↦ hiInf_Mbar _ fun j ↦ by
        let _ := hOre j; dsimp only; rw [finset_sum_oreDiv_one]
        simp_rw [hcompat _ j k, ← mul_smul, ← Finset.sum_smul, hc0, zero_smul]
      choose ch hch using fun s : J ↦
        (mem_span_range_iff_exists_sum (fun i ↦ (y i : R)) s.1).mp s.2
      have hlin : ∀ (s : J) (c : Fin num → R), ∑ i : Fin num, c i * (y i : R) = s.1 →
          ∑ i : Fin num, ch s i • Φ (z i k) = ∑ i : Fin num, c i • Φ (z i k) := fun s c hc ↦ by
        have hw0 := hwell (fun i ↦ ch s i - c i)
          (by simp only [sub_mul, Finset.sum_sub_distrib, hch s, hc, sub_self])
        simpa only [map_sub, map_sum, map_smul, map_zero, sub_smul, Finset.sum_sub_distrib,
          sub_eq_zero] using congrArg Φ hw0
      obtain ⟨g_k, hg_k⟩ := isTInjectiveMod_goldmanQuotient.{u} R_piece M R J
        (isTorsionModule_quotient_ideal_of_tailPow_le R_piece hsub_cov)
        { toFun := fun s ↦ ∑ i : Fin num, ch s i • Φ (z i k)
          map_add' := fun s₁ s₂ ↦ by
            rw [hlin (s₁ + s₂) (ch s₁ + ch s₂) (by simp [add_mul, Finset.sum_add_distrib, hch])]
            simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun r s ↦ by
            rw [hlin (r • s) (fun i ↦ r * ch s i)
              (by simp only [mul_assoc, ← Finset.mul_sum, hch, SetLike.val_smul, smul_eq_mul])]
            simp [mul_smul, Finset.smul_sum] }
      refine ⟨g_k (1 : R), ⟨m', t', fun a ha ↦ ?_, fun d s hs hsd ↦ ?_⟩, fun i ↦ ?_⟩
      · rw [← map_smul, smul_eq_mul, mul_one, hg_k ⟨a, @hsub_cov a ha⟩]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        exact sum_mem fun i _ ↦ (LinearMap.range Φ).smul_mem _ ⟨z i k, rfl⟩
      · obtain ⟨c, hc⟩ :=
          (mem_span_range_iff_exists_sum (fun i ↦ (y i : R)) s).mp (@hsub_cov s hs)
        let w : Mbar := ∑ i : Fin num, c i • z i k; have hsw : s • g_k (1 : R) = Φ w := by
          rw [← map_smul, smul_eq_mul, mul_one, hg_k ⟨s, @hsub_cov s hs⟩]
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [hlin ⟨s, @hsub_cov s hs⟩ c hc, map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (map_smul Φ (c i) (z i k)).symm
        rw [hsw]; refine ⟨w, ?_, rfl⟩; rw [← DirectSum.sum_support_decompose Mbar_piece w]
        refine sum_mem fun r _ ↦ ?_; by_cases hr : r = k + d
        · rw [hr]; exact (DirectSum.decompose Mbar_piece w (k + d)).2
        · suffices h0 : (DirectSum.decompose Mbar_piece w r : Mbar) = 0 by
            rw [h0]; exact zero_mem _
          refine hiInf_Mbar _ fun j ↦ ?_; let _ := hOre j
          have hw_ore : ((w /ₒ (1 : S j)) : OreLocalization (S j) Mbar) =
              s • ((z j k /ₒ y j) : OreLocalization (S j) Mbar) := by
            change ((∑ i : Fin num, c i • z i k) /ₒ (1 : S j) : OreLocalization (S j) Mbar) = _
            rw [finset_sum_oreDiv_one]; simp_rw [hcompat _ j k, ← mul_smul, ← Finset.sum_smul, hc]
          have hdeg_sw : s • ((z j k /ₒ y j) : OreLocalization (S j) Mbar) ∈
              oreLocModulePiece R_piece Mbar_piece (S j) (d + k) :=
  (isLSGModule_oreLocalization hR hSchem.isPositivelySemiGraded (hGood j) hMbar_lsg).2
              d k s hsd _ (AddSubgroup.subset_closure ⟨k + D j, D j, z j k, y j,
                (DirectSum.decompose Mbar_piece (b j) (k + D j)).2, hyD j, by ring, rfl⟩)
          let _ : DirectSum.Decomposition (oreLocModulePiece R_piece Mbar_piece (S j)) :=
            oreLocModuleDecomposition hR (hGood j) hMbar_lsg
          have hdec_eq := congrArg (fun q : OreLocalization (S j) Mbar ↦
            (DirectSum.decompose (oreLocModulePiece R_piece Mbar_piece (S j)) q r :
              OreLocalization (S j) Mbar)) hw_ore
          rwa [oreDiv_one_decompose_component R_piece hR (hGood j) hMbar_lsg w r,
            DirectSum.decompose_of_mem_ne (oreLocModulePiece R_piece Mbar_piece (S j))
              hdeg_sw (by omega)] at hdec_eq
      · have hyJ : (y i : R) ∈ J := Ideal.subset_span ⟨i, rfl⟩
        rw [← map_smul, smul_eq_mul, mul_one, hg_k ⟨(y i : R), hyJ⟩]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [hlin ⟨(y i : R), hyJ⟩ (fun j ↦ if j = i then 1 else 0) (by simp)]; simp
    choose ξ_k hξ_k_mem hξ_k_yi using hex_ξ
    refine ⟨∑ k ∈ K_fin, DirectSum.of (fun r : ℤ ↦ goldmanQuotientPiece R_piece M_piece r) k
      ⟨ξ_k k, hξ_k_mem k⟩, ?_⟩
    simp only [map_sum, DirectSum.coeAddMonoidHom_of]; rw [← sub_eq_zero]
    have hTF_Q := isTorsionFreeModule_goldmanQuotient R_piece M
    rw [isTorsionFreeModule_iff] at hTF_Q; refine hTF_Q _ ⟨m', t', fun a ha ↦ ?_⟩
    obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_sum (fun i ↦ (y i : R)) a).mp (@hsub_cov a ha)
    rw [← hc, smul_sub, Finset.sum_smul, Finset.sum_smul, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_smul, Finset.smul_sum, Finset.sum_congr rfl fun k _ ↦ hξ_k_yi k i, ← map_sum,
        hsum_z i, hb_eq i, ← mul_smul]
/-- The canonical direct-sum decomposition of `Q(M)` for an `LSG` module `M` over a schematic
semi-graded ring (`[CR22, Thm. 4.11]`). -/
@[no_expose, instance_reducible]
noncomputable def goldmanQuotientDecomposition (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) {M : Type v} [AddCommGroup M] [Module R M]
    {M_piece : ℤ → AddSubgroup M} [DirectSum.Decomposition M_piece]
    (hM : IsLSGModule R_piece M_piece) :
    DirectSum.Decomposition (goldmanQuotientPiece R_piece M_piece) :=
  DirectSum.IsInternal.chooseDecomposition (goldmanQuotientPiece R_piece M_piece)
    (goldmanQuotientIsInternal R_piece hR hSchem hM)
omit [DirectSum.Decomposition R_piece] in
private lemma smul_mem_iSup_le_add {N : Type*} [AddCommGroup N] [Module R N]
    {N_piece : ℤ → AddSubgroup N} (hN : IsSemiGradedModule R_piece N_piece)
    (hpos : IsPositivelySemiGraded R_piece) {d₁ b : ℤ} {v₁ : R} (hv₁ : v₁ ∈ R_piece d₁)
    {z : N} (hz : z ∈ ⨆ p ≤ b, N_piece p) : v₁ • z ∈ ⨆ p ≤ d₁ + b, N_piece p :=
  (iSup_le fun p ↦ iSup_le fun _ x hx ↦
    (iSup_le fun q ↦ iSup_le fun _ ↦ le_iSup_of_le q (le_iSup_of_le (by omega) le_rfl) :
      (⨆ q ≤ d₁ + p, N_piece q) ≤ (⨆ q ≤ d₁ + b, N_piece q))
      (hN.smul_mem_iSup_le_of_isPositivelySemiGraded hpos hv₁ hx) :
    (⨆ p ≤ b, N_piece p) ≤
      AddSubgroup.comap (AddMonoidHom.mk' (fun x : N ↦ v₁ • x) fun _ _ ↦ smul_add v₁ _ _)
        (⨆ p ≤ d₁ + b, N_piece p)) hz
/-- `[CR22, Thm. 4.11]` (`main.tex`, Section 3): if `M` is an `LSG` module over a schematic
semi-graded ring `R`, then Goldman's module of quotients `Q(M)` is an `LSG` module. -/
theorem isLSGModule_goldmanQuotient (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) {M : Type v} [AddCommGroup M] [Module R M]
    {M_piece : ℤ → AddSubgroup M} [DirectSum.Decomposition M_piece]
    (hM : IsLSGModule R_piece M_piece) :
    IsLSGModule R_piece (goldmanQuotientPiece R_piece M_piece) := by
  classical
  let _ := hSchem.isNoetherianRing
  obtain ⟨num, S, hOre, hGood, hNonTriv, hCov⟩ := hSchem.exists_covering
  let _ : DirectSum.Decomposition (goldmanQuotientPiece R_piece M_piece) :=
    goldmanQuotientDecomposition R_piece hR hSchem hM
  let T := torsionSubmodule R_piece M; let Mbar := M ⧸ T
  let Mbar_piece := quotientPiece M_piece T; let _ : DirectSum.Decomposition Mbar_piece :=
    quotientDecomposition M_piece (isSemiGradedSubmodule_torsionSubmodule hR hSchem hM)
  have hMbar_lsg : IsLSGModule R_piece Mbar_piece := isLSGModule_quotient_torsionSubmodule hM
  let Φ := goldmanQuotientMk R_piece M; have hΦ_inj := goldmanQuotientMk_injective R_piece M
  refine ⟨fun m k r hr ξ hξ ↦ ?_, ?_⟩
  · let dec := DirectSum.decompose (goldmanQuotientPiece R_piece M_piece)
    have hcomp_zero : ∀ j > (m : ℤ) + k, (dec (r • ξ) j : GoldmanQuotient R_piece M) = 0 := by
      intro j hj; refine eq_zero_of_isTorsionFree_of_forall_ore R_piece S hCov
        (isTorsionFreeModule_goldmanQuotient R_piece M) fun i ↦ ?_
      let _ := hOre i; rcases hξ with ⟨n_ξ, t_ξ, _, hξs⟩
      choose n_l t_l _ h_l using fun l : (dec (r • ξ)).support ↦ (dec (r • ξ) l.1).2
      obtain ⟨y, D, hyD, hyPow⟩ := exists_mem_ore_and_tailPow hR (hGood i) (hNonTriv i)
        (max n_ξ ((dec (r • ξ)).support.attach.sup n_l))
        (max t_ξ ((dec (r • ξ)).support.attach.sup t_l))
      rcases hξs D (y : R) (tailTwoSidedIdeal_pow_le R_piece (le_max_left _ _) (le_max_left _ _)
        hyPow) hyD.1 with ⟨w, hw_mem, hw_eq0⟩
      have hw_eq : Φ w = (y : R) • ξ := hw_eq0
      by_cases hj_supp : j ∈ (dec (r • ξ)).support
      · choose b hb_mem hb_eq0 using fun l (hl : l ∈ (dec (r • ξ)).support) ↦
          h_l ⟨l, hl⟩ D (y : R) (tailTwoSidedIdeal_pow_le R_piece
            (le_trans (Finset.le_sup (f := t_l) (Finset.mem_attach _ ⟨l, hl⟩)) (le_max_right _ _))
            (le_trans (Finset.le_sup (f := n_l) (Finset.mem_attach _ ⟨l, hl⟩)) (le_max_right _ _))
            hyPow) hyD.1
        have hb_eq : ∀ l (hl : l ∈ _), Φ (b l hl) = (y : R) • (dec (r • ξ) l : _) := hb_eq0
        let v_ore := OreLocalization.oreDenom r y; let u_ore := OreLocalization.oreNum r y
        have hore_eq : (v_ore : R) * r = u_ore * (y : R) := OreLocalization.ore_eq r y
        rcases Set.mem_iUnion.mp ((hGood i).1 v_ore.2) with ⟨e, hve⟩
        let u₀ := (DirectSum.decompose R_piece u_ore (e + (m : ℤ) - D) : R)
        have hore_hom : (v_ore : R) * r = u₀ * (y : R) := by
          have hsum_u : u_ore * (y : R) = ∑ p ∈ (DirectSum.decompose R_piece u_ore).support,
              (DirectSum.decompose R_piece u_ore p : R) * (y : R) := by
            conv_lhs => rw [← DirectSum.sum_support_decompose R_piece u_ore, Finset.sum_mul]
          have hcomp := congrArg
            (fun a : R ↦ (DirectSum.decompose R_piece a ((e + (m : ℤ) - D) + D) : R))
            (hore_eq.trans hsum_u)
          conv_lhs at hcomp =>
            rw [show (e + (m : ℤ) - D) + D = e + (m : ℤ) by omega,
              DirectSum.decompose_of_mem_same R_piece (hve.1.2 m r hr)]
          rw [decompose_finsetSum_single (DirectSum.decompose R_piece u_ore).support
              (fun p ↦ p + D) (fun _ _ h ↦ add_right_cancel h)
              (fun p ↦ (DirectSum.decompose R_piece u_ore p : R) * (y : R))
              (fun p _ ↦ by
                rw [add_comm]; exact hyD.2 p _ (DirectSum.decompose R_piece u_ore p).2)
              (e + (m : ℤ) - D)] at hcomp; split_ifs at hcomp with hp0
          · exact hcomp
          · have hu0 : u₀ = 0 := congrArg Subtype.val
              (DFinsupp.notMem_support_iff (f := DirectSum.decompose R_piece u_ore).mp hp0)
            rw [hu0, zero_mul]; exact hcomp
        obtain ⟨u₁, hu₁, v₁, hv₁, huv₁⟩ := (hGood i).2.1 y y.2 (v_ore : R)
          (Set.mem_iUnion.mpr ⟨e, hve.1⟩)
        rcases Set.mem_iUnion.mp hu₁ with ⟨e₁, hu₁m⟩
        rcases Set.mem_iUnion.mp ((hGood i).1 hv₁) with ⟨d₁, hv₁d⟩
        have hsum_Mbar : u₁ • ∑ l ∈ (dec (r • ξ)).support.attach, b l.1 l.2 = v₁ • (u₀ • w) := by
          apply hΦ_inj; rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
          change u₁ • Φ (∑ l ∈ (dec (r • ξ)).support.attach, b l.1 l.2) = v₁ • u₀ • Φ w
          rw [hw_eq, map_sum, Finset.sum_congr rfl fun l _ ↦ hb_eq l.1 l.2,
            ← Finset.smul_sum, ← mul_smul, huv₁, mul_smul,
            Finset.sum_attach (dec (r • ξ)).support
              (fun x ↦ (dec (r • ξ) x : GoldmanQuotient R_piece M)),
            DirectSum.sum_support_decompose (goldmanQuotientPiece R_piece M_piece) (r • ξ)]
          refine congrArg (fun x ↦ v₁ • x) ?_; rw [← mul_smul, hore_hom, mul_smul]
        by_cases hzero : v₁ * (v_ore : R) = 0
        · exact ⟨v₁ * (v_ore : R), (S i).mul_mem hv₁ v_ore.2, by rw [hzero, zero_smul]⟩
        · have hdeg : e₁ + D = d₁ + e := degree_eq_of_mem_piece_of_ne_zero R_piece
            (huv₁ ▸ hu₁m.2 D _ (hyD.1.1)) (hv₁d.1.2 e _ (hve.1.1)) hzero
          have hvuw_mem : v₁ • (u₀ • w) ∈
              ⨆ p ≤ d₁ + ((e + (m : ℤ) - D) + (k + D)), Mbar_piece p :=
            smul_mem_iSup_le_add R_piece hMbar_lsg.1 hSchem.isPositivelySemiGraded hv₁d.1.1
              (hMbar_lsg.1.smul_mem_iSup_le_of_isPositivelySemiGraded
                hSchem.isPositivelySemiGraded (DirectSum.decompose R_piece u_ore _).2 hw_mem)
          have hrhs0 := decompose_eq_zero_of_mem_iSup_le hvuw_mem (j := e₁ + (j + D)) (by omega)
          have hlhs : (DirectSum.decompose Mbar_piece
              (u₁ • ∑ l ∈ (dec (r • ξ)).support.attach, b l.1 l.2)
              (e₁ + (j + D)) : Mbar) = u₁ • b j hj_supp := by
            rw [Finset.smul_sum, decompose_finsetSum_single _
              (fun l : (dec (r • ξ)).support ↦ e₁ + (l.1 + D))
              (fun _ _ h ↦ Subtype.ext (add_right_cancel (add_left_cancel h))) _
              (fun l _ ↦ hMbar_lsg.2 e₁ (l.1 + D) u₁ hu₁m _ (hb_mem l.1 l.2)) ⟨j, hj_supp⟩,
              ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_attach _ _) hnot]
          have hub0 : u₁ • b j hj_supp = 0 := by rw [← hlhs, hsum_Mbar, hrhs0]
          exact ⟨v₁ * (v_ore : R), (S i).mul_mem hv₁ v_ore.2, by
            rw [← huv₁, mul_smul, ← hb_eq j hj_supp, ← map_smul, hub0, map_zero]⟩
      · exact ⟨1, (S i).one_mem, by
          rw [DFinsupp.notMem_support_iff (f := dec (r • ξ)).mp hj_supp]; simp⟩
    rw [← DirectSum.sum_support_decompose (goldmanQuotientPiece R_piece M_piece) (r • ξ)]
    refine sum_mem fun j hj ↦ ?_; have hjle : j ≤ (m : ℤ) + k := by
      by_contra! hgt
      exact (DFinsupp.mem_support_iff (f := dec (r • ξ)).mp hj) (Subtype.ext (hcomp_zero j hgt))
    exact AddSubgroup.mem_iSup_of_mem j (AddSubgroup.mem_iSup_of_mem hjle (dec (r • ξ) j).2)
  · rintro m k r hr ξ ⟨n, t, ha, hs⟩
    exact ⟨n, t,
      fun a ha' ↦ by rw [← mul_smul]; exact ha _ (TwoSidedIdeal.mul_mem_right _ a r ha'),
      fun d u hu hud ↦ by
        rw [← mul_smul, show m + k + d = k + (d + m) by omega]
        exact hs _ _ (TwoSidedIdeal.mul_mem_right _ u r hu) (mul_mem_strictRightPiece hud hr)⟩
/-- Any element in `LinearMap.range Φ_M ∩ Q(M)_r` lies in the `r`-th homogeneous piece of
`LinearMap.range Φ_M` (`main.tex`, Section 3). -/
theorem range_inter_goldmanQuotientPiece_eq (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) {M : Type v} [AddCommGroup M] [Module R M]
    {M_piece : ℤ → AddSubgroup M} [DirectSum.Decomposition M_piece]
    (hM : IsLSGModule R_piece M_piece) {r : ℤ} {y : M ⧸ torsionSubmodule R_piece M}
    (hy : goldmanQuotientMk R_piece M y ∈ goldmanQuotientPiece R_piece M_piece r) :
    goldmanQuotientMk R_piece M y ∈ goldmanImagePiece R_piece M_piece r := by
  classical
  let _ := hSchem.isNoetherianRing
  obtain ⟨num, S, hOre, hGood, hNonTriv, hCov⟩ := hSchem.exists_covering
  let T := torsionSubmodule R_piece M; let Mbar_piece := quotientPiece M_piece T
  let _ : DirectSum.Decomposition Mbar_piece :=
    quotientDecomposition M_piece (isSemiGradedSubmodule_torsionSubmodule hR hSchem hM)
  have hMbar_lsg : IsLSGModule R_piece Mbar_piece := isLSGModule_quotient_torsionSubmodule hM
  rcases hy with ⟨n, t, _, hys⟩
  have hcomp0 : ∀ j ≠ r, (DirectSum.decompose Mbar_piece y j : M ⧸ T) = 0 := by
    intro j hjr; refine eq_zero_of_isTorsionFree_of_forall_ore R_piece S hCov
      (isTorsionFreeModule_quotient_torsionSubmodule M) fun i ↦ ?_; let _ := hOre i
    obtain ⟨yi, D, hyD, hyPow⟩ := exists_mem_ore_and_tailPow hR (hGood i) (hNonTriv i) n t
    rcases hys D (yi : R) hyPow hyD.1 with ⟨wi, hwi_mem, hwi_eq⟩
    have hwi_y : wi = (yi : R) • y := goldmanQuotientMk_injective R_piece M
      (hwi_eq.trans (LinearMap.map_smul (goldmanQuotientMk R_piece M) (yi : R) y).symm)
    refine ⟨(yi : R), yi.2, ?_⟩; have hdec_eq := congrArg
      (fun u : M ⧸ T ↦ (DirectSum.decompose Mbar_piece u (D + j) : M ⧸ T)) hwi_y
    rw [smul_decompose_component_of_strictRight R_piece Mbar_piece hMbar_lsg hyD.1 y j,
      DirectSum.decompose_of_mem_ne Mbar_piece hwi_mem (by omega)] at hdec_eq
    exact hdec_eq.symm
  refine ⟨y, ?_, rfl⟩; rw [← DirectSum.sum_support_decompose Mbar_piece y]
  refine sum_mem fun j _ ↦ ?_; by_cases hjr : j = r
  · subst hjr; exact (DirectSum.decompose Mbar_piece y j).2
  · rw [hcomp0 j hjr]; exact zero_mem _
/-- Proposition 3.9 (`main.tex`, Section 3): if `M` is an `LSG` module over a schematic
semi-graded ring `R`, then Goldman's module of quotients `Q(M)` is `T`-closed in `LSG-R`. -/
theorem isTClosedLSG_goldmanQuotient (hR : IsSemiGradedRing R_piece)
    (hSchem : IsSchematicRing R_piece) {M : Type v} [AddCommGroup M] [Module R M]
    {M_piece : ℤ → AddSubgroup M} [DirectSum.Decomposition M_piece]
    (hM : IsLSGModule R_piece M_piece) {N : Type w} [AddCommGroup N] [Module R N]
    {N_piece : ℤ → AddSubgroup N}
    (hN : IsLSGModule R_piece N_piece) (N' : Submodule R N)
    (hTors : IsTorsionModule R_piece (N ⧸ N'))
    (f : N' →ₗ[R] GoldmanQuotient R_piece M)
    (hf : IsHomogeneousLinearMap (fun k : ℤ ↦ (N_piece k).comap N'.subtype.toAddMonoidHom)
      (goldmanQuotientPiece R_piece M_piece) f) :
    ∃! g : N →ₗ[R] GoldmanQuotient R_piece M,
      IsHomogeneousLinearMap N_piece (goldmanQuotientPiece R_piece M_piece) g ∧
      ∀ x : N', g x = f x := by
  let _ := hSchem.isNoetherianRing
  obtain ⟨g, hg_ext, hg_uniq⟩ := isTClosedMod_goldmanQuotient.{w} R_piece M N N' hTors f
  refine ⟨g, ⟨?_, hg_ext⟩, fun g' ⟨_, hg'_ext⟩ ↦ hg_uniq g' hg'_ext⟩
  intro k m hm; rw [isTorsionModule_iff] at hTors
  rcases hTors (Submodule.Quotient.mk m) with ⟨n₁, t₁, hm_tors⟩
  have hq_tors := isTorsionModule_quotient_range_goldmanQuotientMk R_piece M
  rw [isTorsionModule_iff] at hq_tors
  rcases hq_tors (Submodule.Quotient.mk (g m)) with ⟨n₂, t₂, hgm_tors⟩
  refine ⟨max n₁ n₂, max t₁ t₂, fun a ha ↦ ?_, fun d s hs hsd ↦ ?_⟩
  · have h0 := hgm_tors a
      (tailTwoSidedIdeal_pow_le R_piece (le_max_right _ _) (le_max_right _ _) ha)
    rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
  · have h0₁ := hm_tors s
      (tailTwoSidedIdeal_pow_le R_piece (le_max_left _ _) (le_max_left _ _) hs)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0₁
    have h0₂ := hgm_tors s
      (tailTwoSidedIdeal_pow_le R_piece (le_max_right _ _) (le_max_right _ _) hs)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0₂
    rcases h0₂ with ⟨y, hy⟩
    have hfy : goldmanQuotientMk R_piece M y ∈ goldmanQuotientPiece R_piece M_piece (k + d) := by
      rw [hy, ← map_smul, hg_ext ⟨s • m, h0₁⟩]
      exact hf (k + d) ⟨s • m, h0₁⟩ (by rw [add_comm]; exact hN.2 d k s hsd m hm)
    rw [← hy]; exact range_inter_goldmanQuotientPiece_eq R_piece hR hSchem hM hfy
end Construction
end GoldmanQuotient
end Papers.arxiv_2401_15631
