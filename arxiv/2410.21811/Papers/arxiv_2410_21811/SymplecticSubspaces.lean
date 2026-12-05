module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zongbo Bao, Philippe van Dordrecht, Jonas
   Helsen, "Tolerant testing of stabilizer states with a polynomial gap via a generalized
   uncertainty relation", arXiv:2410.21811, https://arxiv.org/abs/2410.21811. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21811.WeylOperators

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Trace.Basic

/-!
# Symplectic Decomposition, Lagrangian Extension, and Isotropic Covers

This module proves the binary symplectic linear algebra results used in Section 4 of
arXiv:2410.21811:

* `Papers.arxiv_2410_21811.exists_lagrangian_of_isotropic`: every isotropic subspace of
  `𝔽₂^{2n}` extends to a Lagrangian subspace (`main.tex:722, 748`).
* `Papers.arxiv_2410_21811.exists_symplectic_decomp`: canonical Darboux/symplectic decomposition
  `V ≃ₗ[ZMod 2] PhaseSpace k × (Fin m → ZMod 2)` with `k + m ≤ n` and `|V| = 2^{2k+m}`
  (`main.tex:635-638`).
* `Papers.arxiv_2410_21811.exists_isotropic_cover`: Lemma 12 of Leung et al. (2012)
  (`main.tex:710-712`), covering `V` by `2^k + 1` isotropic subspaces via a Desarguesian spread on
  `GaloisField 2 k`.
-/

public section

noncomputable section

open scoped Finset

namespace Papers.arxiv_2410_21811

section LagrangianExtension

/-- Every isotropic subspace `V₀ ≤ 𝔽₂^{2n}` extends to a Lagrangian subspace `L ≥ V₀`
(`main.tex:722, 748`). -/
theorem exists_lagrangian_of_isotropic {n : ℕ} {V₀ : Submodule (ZMod 2) (PhaseSpace n)}
    (hiso : IsIsotropic V₀) :
    ∃ L : Submodule (ZMod 2) (PhaseSpace n), V₀ ≤ L ∧ IsLagrangian L := by
  classical
  suffices ∀ d : ℕ, ∀ V : Submodule (ZMod 2) (PhaseSpace n),
      IsIsotropic V → 2 ^ n - Nat.card V ≤ d →
      ∃ L : Submodule (ZMod 2) (PhaseSpace n), V ≤ L ∧ IsLagrangian L by
    exact this (2 ^ n - Nat.card V₀) V₀ hiso le_rfl
  intro d
  induction d with
  | zero =>
    intro V hV hd
    have hle : Nat.card V ≤ 2 ^ n := card_le_two_pow_of_isIsotropic hV
    have heq : Nat.card V = 2 ^ n := by omega
    exact ⟨V, le_rfl, hV, heq⟩
  | succ d ih =>
    intro V hV hd
    have hle : Nat.card V ≤ 2 ^ n := card_le_two_pow_of_isIsotropic hV
    by_cases heq : Nat.card V = 2 ^ n
    · exact ⟨V, le_rfl, hV, heq⟩
    · have hlt : Nat.card V < 2 ^ n := lt_of_le_of_ne hle heq
      have hprod := card_mul_card_sympOrth V
      have h4 : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
      have hlt_orth : Nat.card V < Nat.card (sympOrth V) := by
        have hVpos : 0 < Nat.card V := by
          have : Nonempty V := ⟨0⟩; exact Nat.card_pos
        nlinarith
      have hex : ∃ v ∈ sympOrth V, v ∉ V := by
        by_contra hall; push Not at hall
        have hsub : (sympOrth V : Set (PhaseSpace n)) ⊆ (V : Set (PhaseSpace n)) := hall
        have hcard : Nat.card (sympOrth V) ≤ Nat.card V := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          let f : sympOrth V → V := fun x ↦ ⟨x.1, hsub x.2⟩
          exact Fintype.card_le_of_injective f fun a b h ↦
            Subtype.ext (congrArg (fun y : V ↦ y.1) h)
        omega
      obtain ⟨v, hv_orth, hv_not⟩ := hex
      let V₁ : Submodule (ZMod 2) (PhaseSpace n) := V ⊔ Submodule.span (ZMod 2) {v}
      have hV₁_iso : IsIsotropic V₁ := by
        intro x hx y hy
        rw [Submodule.mem_sup] at hx hy
        obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
        obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy
        rw [Submodule.mem_span_singleton] at hx₂ hy₂
        obtain ⟨a, rfl⟩ := hx₂
        obtain ⟨b, rfl⟩ := hy₂
        have hvx₁ : sympInner x₁ v = 0 := hv_orth x₁ hx₁
        have hvy₁ : sympInner y₁ v = 0 := hv_orth y₁ hy₁
        rw [sympInner_add_left, sympInner_add_right, sympInner_add_right,
          hV x₁ hx₁ y₁ hy₁, sympInner_smul_right, hvx₁, mul_zero,
          sympInner_smul_left, sympInner_comm v y₁, hvy₁, mul_zero,
          sympInner_smul_left, sympInner_smul_right, sympInner_self, mul_zero, mul_zero]
        simp
      have hcard_lt : Nat.card V < Nat.card V₁ := by
        have hsub : (V : Set (PhaseSpace n)).toFinset ⊂ (V₁ : Set (PhaseSpace n)).toFinset := by
          refine Set.toFinset_ssubset_toFinset.mpr
            ⟨fun x hx ↦ Submodule.mem_sup_left hx, fun h ↦ hv_not (h ?_)⟩
          exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton v))
        have hclt := Finset.card_lt_card hsub
        rw [Set.toFinset_card, Set.toFinset_card, ← Nat.card_eq_fintype_card,
          ← Nat.card_eq_fintype_card] at hclt
        exact hclt
      have hgap : 2 ^ n - Nat.card V₁ ≤ d := by omega
      obtain ⟨L, hV₁L, hLag⟩ := ih V₁ hV₁_iso hgap
      exact ⟨L, le_trans le_sup_left hV₁L, hLag⟩

end LagrangianExtension

section SymplecticDecomposition

private def phaseSpaceSuccEquiv (k : ℕ) :
    (PhaseSpace 1 × PhaseSpace k) ≃ₗ[ZMod 2] PhaseSpace (k + 1) where
  toFun := fun p ↦ (Fin.cons (p.1.1 0) p.2.1, Fin.cons (p.1.2 0) p.2.2)
  invFun := fun x ↦ ((fun _ ↦ x.1 0, fun _ ↦ x.2 0), (Fin.tail x.1, Fin.tail x.2))
  map_add' := fun _ _ ↦ by
    refine Prod.ext ?_ ?_ <;> ext i <;> refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp
  map_smul' := fun _ _ ↦ by
    refine Prod.ext ?_ ?_ <;> ext i <;> refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp
  left_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · ext i; fin_cases i; simp
    · ext i; fin_cases i; simp
    · ext i; simp
    · ext i; simp
  right_inv := fun ⟨a, b⟩ ↦ by
    refine Prod.ext ?_ ?_ <;> ext i <;> refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp [Fin.tail]

private theorem sympInner_phaseSpaceSuccEquiv (k : ℕ)
    (p q : PhaseSpace 1 × PhaseSpace k) :
    sympInner (phaseSpaceSuccEquiv k p) (phaseSpaceSuccEquiv k q) =
      sympInner p.1 q.1 + sympInner p.2 q.2 := by
  simp only [phaseSpaceSuccEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sympInner_cons, sympInner_fin_one]

/-- **Canonical symplectic decomposition** (`main.tex:635-638`): every subspace `V ≤ 𝔽₂^{2n}` is
symplectically linearly equivalent to `𝔽₂^{2k} × 𝔽₂^m` with `k + m ≤ n` and `|V| = 2^{2k + m}`. -/
theorem exists_symplectic_decomp {n : ℕ} (V : Submodule (ZMod 2) (PhaseSpace n)) :
    ∃ (k m : ℕ) (e : V ≃ₗ[ZMod 2] PhaseSpace k × (Fin m → ZMod 2)),
      k + m ≤ n ∧ Nat.card V = 2 ^ (2 * k + m) ∧
      ∀ x y : V, sympInner x.1 y.1 = sympInner (e x).1 (e y).1 := by
  classical
  suffices hcore : ∀ c : ℕ, ∀ W : Submodule (ZMod 2) (PhaseSpace n), Nat.card W ≤ c →
      ∃ (k m : ℕ) (e : W ≃ₗ[ZMod 2] PhaseSpace k × (Fin m → ZMod 2)),
        ∀ x y : W, sympInner x.1 y.1 = sympInner (e x).1 (e y).1 by
    obtain ⟨k, m, e, hsymp⟩ := hcore (Nat.card V) V le_rfl
    have hcard : Nat.card V = 2 ^ (2 * k + m) := by
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
      simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      rw [← pow_add, ← pow_add, two_mul]
    have hkm : k + m ≤ n := by
      let isoTgt : Submodule (ZMod 2) (PhaseSpace k × (Fin m → ZMod 2)) :=
        { carrier := {p | p.1.1 = 0}
          add_mem' := fun {a b} ha hb ↦ by
            change a.1.1 + b.1.1 = 0
            rw [show a.1.1 = 0 from ha, show b.1.1 = 0 from hb, add_zero]
          zero_mem' := rfl
          smul_mem' := fun c {a} ha ↦ by
            change c • a.1.1 = 0
            rw [show a.1.1 = 0 from ha, smul_zero] }
      let isoV : Submodule (ZMod 2) (PhaseSpace n) :=
        (isoTgt.comap e.toLinearMap).map V.subtype
      have hiso : IsIsotropic isoV := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        change sympInner x.1 y.1 = 0
        rw [hsymp x y]
        have hx0 : (e x).1.1 = 0 := hx
        have hy0 : (e y).1.1 = 0 := hy
        exact sympInner_eq_zero_of_fst_eq_zero hx0 hy0
      have hcard_iso : Nat.card isoV = 2 ^ (k + m) := by
        have hmemV : ∀ x : isoV, x.1 ∈ V := fun ⟨_, x, _, hval⟩ ↦ hval ▸ x.2
        have hmemT : ∀ x : isoV, e ⟨x.1, hmemV x⟩ ∈ isoTgt := by
          rintro ⟨_, x, hx', rfl⟩
          exact hx'
        let eq1 : isoV ≃ isoTgt :=
          { toFun := fun x ↦ ⟨e ⟨x.1, hmemV x⟩, hmemT x⟩
            invFun := fun p ↦ ⟨(e.symm p.1).1, ⟨e.symm p.1, by simp, rfl⟩⟩
            left_inv := fun x ↦ Subtype.ext (by simp)
            right_inv := fun p ↦ Subtype.ext (by simp) }
        let eq2 : isoTgt ≃ (Fin k → ZMod 2) × (Fin m → ZMod 2) :=
          { toFun := fun p ↦ (p.1.1.2, p.1.2)
            invFun := fun q ↦ ⟨((0, q.1), q.2), rfl⟩
            left_inv := fun ⟨⟨⟨a, b⟩, r⟩, ha⟩ ↦
              Subtype.ext (Prod.ext (Prod.ext (show a = 0 from ha).symm rfl) rfl)
            right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr (eq1.trans eq2), Nat.card_eq_fintype_card]
        simp [pow_add]
      have hle := card_le_two_pow_of_isIsotropic hiso
      rw [hcard_iso] at hle
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle
    exact ⟨k, m, e, hkm, hcard, hsymp⟩
  intro c
  induction c with
  | zero =>
    intro W hW
    have : Nonempty W := ⟨0⟩
    have := Nat.card_pos (α := W)
    omega
  | succ c ih =>
    intro W hW
    by_cases hiso : IsIsotropic W
    · let m := Module.finrank (ZMod 2) W
      let b : Module.Basis (Fin m) (ZMod 2) W := Module.finBasis (ZMod 2) W
      let e : W ≃ₗ[ZMod 2] PhaseSpace 0 × (Fin m → ZMod 2) :=
        { toFun := fun x ↦ (0, b.equivFun x)
          invFun := fun p ↦ b.equivFun.symm p.2
          map_add' := fun x y ↦ by simp
          map_smul' := fun r x ↦ by simp
          left_inv := fun x ↦ by simp
          right_inv := fun ⟨p, q⟩ ↦ by
            refine Prod.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
              (b.equivFun.apply_symm_apply q) }
      refine ⟨0, m, e, fun x y ↦ ?_⟩
      rw [hiso x.1 x.2 y.1 y.2]
      exact (sympInner_zero_dim _ _).symm
    · have hex : ∃ u ∈ W, ∃ v ∈ W, sympInner u v = 1 := not_isIsotropic_iff.mp hiso
      obtain ⟨u, hu, v, hv, huv⟩ := hex
      let W' : Submodule (ZMod 2) (PhaseSpace n) :=
        { carrier := {w : PhaseSpace n | w ∈ W ∧ sympInner w u = 0 ∧ sympInner w v = 0}
          add_mem' := fun {a b} ha hb ↦ ⟨W.add_mem ha.1 hb.1,
            by rw [sympInner_add_left, ha.2.1, hb.2.1, add_zero],
            by rw [sympInner_add_left, ha.2.2, hb.2.2, add_zero]⟩
          zero_mem' := ⟨W.zero_mem, sympInner_zero_left u, sympInner_zero_left v⟩
          smul_mem' := fun r {a} ha ↦ ⟨W.smul_mem r ha.1,
            by rw [sympInner_smul_left, ha.2.1, mul_zero],
            by rw [sympInner_smul_left, ha.2.2, mul_zero]⟩ }
      have hcard_lt : Nat.card W' < Nat.card W := by
        have hsub : (W' : Set (PhaseSpace n)).toFinset ⊂ (W : Set (PhaseSpace n)).toFinset := by
          refine Set.toFinset_ssubset_toFinset.mpr ⟨fun x hx ↦ hx.1, fun h ↦ ?_⟩
          have hu' : u ∈ W' := h hu
          have h0 : sympInner u v = 0 := hu'.2.2
          rw [huv] at h0
          exact one_ne_zero h0
        have hclt := Finset.card_lt_card hsub
        rw [Set.toFinset_card, Set.toFinset_card, ← Nat.card_eq_fintype_card,
          ← Nat.card_eq_fintype_card] at hclt
        exact hclt
      obtain ⟨k', m', e', hsymp'⟩ := ih W' (by omega)
      have hproj_mem : ∀ x : W, x.1 + sympInner x.1 v • u + sympInner x.1 u • v ∈ W' := fun x ↦ by
        refine ⟨W.add_mem (W.add_mem x.2 (W.smul_mem _ hu)) (W.smul_mem _ hv), ?_, ?_⟩
        · rw [sympInner_add_left, sympInner_add_left, sympInner_smul_left, sympInner_self,
            mul_zero, add_zero, sympInner_smul_left, sympInner_comm v u, huv, mul_one,
            CharTwo.add_self_eq_zero]
        · rw [sympInner_add_left, sympInner_add_left, sympInner_smul_left, huv, mul_one,
            sympInner_smul_left, sympInner_self, mul_zero, add_zero, CharTwo.add_self_eq_zero]
      let splitE : W ≃ₗ[ZMod 2] PhaseSpace 1 × W' :=
        { toFun := fun x ↦ ((fun _ ↦ sympInner x.1 v, fun _ ↦ sympInner x.1 u),
            ⟨x.1 + sympInner x.1 v • u + sympInner x.1 u • v, hproj_mem x⟩)
          invFun := fun p ↦ ⟨p.1.1 0 • u + p.1.2 0 • v + p.2.1,
            W.add_mem (W.add_mem (W.smul_mem _ hu) (W.smul_mem _ hv)) p.2.2.1⟩
          map_add' := fun x y ↦ by
            refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_)
            · ext _; simp [sympInner_add_left]
            · ext _; simp [sympInner_add_left]
            · change (x + y).1 + sympInner (x + y).1 v • u + sympInner (x + y).1 u • v =
                (x.1 + sympInner x.1 v • u + sympInner x.1 u • v) +
                  (y.1 + sympInner y.1 v • u + sympInner y.1 u • v)
              simp only [Submodule.coe_add, sympInner_add_left, add_smul]
              abel
          map_smul' := fun r x ↦ by
            refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_)
            · ext _; simp [sympInner_smul_left]
            · ext _; simp [sympInner_smul_left]
            · change (r • x).1 + sympInner (r • x).1 v • u + sympInner (r • x).1 u • v =
                r • (x.1 + sympInner x.1 v • u + sympInner x.1 u • v)
              simp only [SetLike.val_smul, sympInner_smul_left, smul_add, smul_smul]
          left_inv := fun x ↦ by
            apply Subtype.ext
            change sympInner x.1 v • u + sympInner x.1 u • v +
              (x.1 + sympInner x.1 v • u + sympInner x.1 u • v) = x.1
            have h1 : sympInner x.1 v • u + sympInner x.1 v • u = 0 := phaseSpace_add_self _
            have h2 : sympInner x.1 u • v + sympInner x.1 u • v = 0 := phaseSpace_add_self _
            calc sympInner x.1 v • u + sympInner x.1 u • v +
                  (x.1 + sympInner x.1 v • u + sympInner x.1 u • v)
                = x.1 + (sympInner x.1 v • u + sympInner x.1 v • u) +
                    (sympInner x.1 u • v + sympInner x.1 u • v) := by abel
              _ = x.1 := by rw [h1, h2, add_zero, add_zero]
          right_inv := fun ⟨⟨a, b⟩, w⟩ ↦ by
            have hval_v : sympInner (a 0 • u + b 0 • v + w.1) v = a 0 := by
              rw [sympInner_add_left, sympInner_add_left, sympInner_smul_left, huv, mul_one,
                sympInner_smul_left, sympInner_self, mul_zero, add_zero, w.2.2.2, add_zero]
            have hval_u : sympInner (a 0 • u + b 0 • v + w.1) u = b 0 := by
              rw [sympInner_add_left, sympInner_add_left, sympInner_smul_left, sympInner_self,
                mul_zero, zero_add, sympInner_smul_left, sympInner_comm v u, huv, mul_one,
                w.2.2.1, add_zero]
            refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_)
            · ext i; fin_cases i; exact hval_v
            · ext i; fin_cases i; exact hval_u
            · dsimp only
              rw [hval_v, hval_u]
              have h1 : a 0 • u + a 0 • u = 0 := phaseSpace_add_self _
              have h2 : b 0 • v + b 0 • v = 0 := phaseSpace_add_self _
              calc a 0 • u + b 0 • v + w.1 + a 0 • u + b 0 • v
                  = w.1 + (a 0 • u + a 0 • u) + (b 0 • v + b 0 • v) := by abel
                _ = w.1 := by rw [h1, h2, add_zero, add_zero] }
      let e : W ≃ₗ[ZMod 2] PhaseSpace (k' + 1) × (Fin m' → ZMod 2) :=
        splitE.trans
          (((LinearEquiv.refl (ZMod 2) (PhaseSpace 1)).prodCongr e').trans
            ((LinearEquiv.prodAssoc (ZMod 2) (PhaseSpace 1) (PhaseSpace k')
                (Fin m' → ZMod 2)).symm.trans
              ((phaseSpaceSuccEquiv k').prodCongr
                (LinearEquiv.refl (ZMod 2) (Fin m' → ZMod 2)))))
      refine ⟨k' + 1, m', e, fun x y ↦ ?_⟩
      have hx := (splitE.symm_apply_apply x).symm
      have hy := (splitE.symm_apply_apply y).symm
      set px := splitE x
      set py := splitE y
      have hsymp_split : sympInner x.1 y.1 = sympInner px.1 py.1 + sympInner px.2.1 py.2.1 := by
        have hx' : x.1 = px.1.1 0 • u + px.1.2 0 • v + px.2.1 := congrArg Subtype.val hx
        have hy' : y.1 = py.1.1 0 • u + py.1.2 0 • v + py.2.1 := congrArg Subtype.val hy
        rw [hx', hy']
        simp only [sympInner_add_left, sympInner_add_right, sympInner_smul_left,
          sympInner_smul_right, sympInner_self, huv, sympInner_comm v u,
          px.2.2.2.1, px.2.2.2.2, py.2.2.2.1, py.2.2.2.2,
          sympInner_comm u py.2.1, sympInner_comm v py.2.1]
        rw [sympInner_fin_one]
        ring
      have he_eq : ∀ z : W, (e z).1 = phaseSpaceSuccEquiv k' ((splitE z).1, (e' (splitE z).2).1) :=
        fun _ ↦ rfl
      rw [he_eq x, he_eq y, sympInner_phaseSpaceSuccEquiv, ← hsymp' px.2 py.2, hsymp_split]

end SymplecticDecomposition

section IsotropicCover

/-- **Lemma 12 of Leung et al. (2012)** (`main.tex:710-712`): any subspace `V ≤ 𝔽₂^{2n}` with
symplectic decomposition `V ≃ₗ[ZMod 2] PhaseSpace k × (Fin m → ZMod 2)` can be covered by
`2^k + 1` isotropic subspaces of `V` (constructed via a Desarguesian spread on `GF(2^k)`). -/
theorem exists_isotropic_cover {n k m : ℕ} {V : Submodule (ZMod 2) (PhaseSpace n)}
    (e : V ≃ₗ[ZMod 2] PhaseSpace k × (Fin m → ZMod 2))
    (hsymp : ∀ x y : V, sympInner x.1 y.1 = sympInner (e x).1 (e y).1) :
    ∃ L : Fin (2 ^ k + 1) → Submodule (ZMod 2) (PhaseSpace n),
      (∀ i, L i ≤ V ∧ IsIsotropic (L i)) ∧ ∀ x ∈ V, ∃ i, x ∈ L i := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hV_iso : IsIsotropic V := fun x hx y hy ↦ by
      rw [hsymp ⟨x, hx⟩ ⟨y, hy⟩]
      exact sympInner_zero_dim _ _
    exact ⟨fun _ ↦ V, fun _ ↦ ⟨le_rfl, hV_iso⟩, fun x hx ↦ ⟨⟨0, by norm_num⟩, hx⟩⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let K := GaloisField 2 k
    let : Fintype K := Fintype.ofFinite K
    have hk_ne : k ≠ 0 := hk.ne'
    have hfinrank : Module.finrank (ZMod 2) K = k := GaloisField.finrank 2 hk_ne
    have hcardK : Fintype.card K = 2 ^ k := by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 k hk_ne
    have hsep : Algebra.IsSeparable (ZMod 2) K := ⟨fun x ↦ by
      have hdvd : minpoly (ZMod 2) x ∣
          (Polynomial.X ^ 2 ^ k - Polynomial.X : Polynomial (ZMod 2)) :=
        minpoly.dvd (ZMod 2) x (by
          simp only [map_sub, map_pow, Polynomial.aeval_X, ← hcardK, FiniteField.pow_card,
            sub_self])
      exact (galois_poly_separable 2 (2 ^ k) (dvd_pow (dvd_refl 2) hk_ne)).of_dvd hdvd⟩
    have htr_ne : Algebra.trace (ZMod 2) K ≠ 0 := Algebra.trace_ne_zero (ZMod 2) K
    have hex_tr : ∃ u : K, Algebra.trace (ZMod 2) K u ≠ 0 := by
      by_contra hall; push Not at hall
      exact htr_ne (LinearMap.ext hall)
    obtain ⟨u₀, hu₀⟩ := hex_tr
    let b : Module.Basis (Fin k) (ZMod 2) K :=
      (Module.finBasis (ZMod 2) K).reindex (finCongr hfinrank)
    let e₁ : K ≃ₗ[ZMod 2] (Fin k → ZMod 2) := b.equivFun
    let e₂_lin : K →ₗ[ZMod 2] (Fin k → ZMod 2) :=
      { toFun := fun y i ↦ Algebra.trace (ZMod 2) K (b i * y)
        map_add' := fun y₁ y₂ ↦ by ext i; simp [mul_add, map_add]
        map_smul' := fun r y ↦ by ext i; simp [map_smul] }
    have he₂_inj : Function.Injective e₂_lin := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      by_contra hy0
      have hall0 : ∀ a : K, Algebra.trace (ZMod 2) K (a * y) = 0 := fun a ↦ by
        have ha : a = ∑ i : Fin k, e₁ a i • b i := (b.sum_repr a).symm
        rw [ha, Finset.sum_mul, map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Algebra.smul_mul_assoc, map_smul]
        have hi : Algebra.trace (ZMod 2) K (b i * y) = 0 := congrFun hy i
        rw [hi, smul_zero]
      have hcontra := hall0 (u₀ * y⁻¹)
      rw [mul_assoc, inv_mul_cancel₀ hy0, mul_one] at hcontra
      exact hu₀ hcontra
    have he₂_bij : Function.Bijective e₂_lin :=
      (Fintype.bijective_iff_injective_and_card e₂_lin).mpr
        ⟨he₂_inj, by simp [hcardK]⟩
    let e₂ : K ≃ₗ[ZMod 2] (Fin k → ZMod 2) := LinearEquiv.ofBijective e₂_lin he₂_bij
    have hdot_trace : ∀ a y : K,
        (∑ i : Fin k, e₁ a i * e₂ y i) = Algebra.trace (ZMod 2) K (a * y) :=
      fun a y ↦ by
        have ha : a = ∑ i : Fin k, e₁ a i • b i := (b.sum_repr a).symm
        conv_rhs => rw [ha, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
        rfl
    let ψ : (K × K) ≃ₗ[ZMod 2] PhaseSpace k := e₁.prodCongr e₂
    have hψ_symp : ∀ p q : K × K, sympInner (ψ p) (ψ q) =
        Algebra.trace (ZMod 2) K (p.1 * q.2 + p.2 * q.1) := fun p q ↦ by
      simp only [sympInner_eq_sum, ψ, LinearEquiv.prodCongr_apply]
      rw [hdot_trace p.1 q.2]
      have hcomm : (∑ i : Fin k, e₂ p.2 i * e₁ q.1 i) = ∑ i : Fin k, e₁ q.1 i * e₂ p.2 i :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm, hdot_trace q.1 p.2, mul_comm q.1 p.2, map_add]
    let slopeSub (lam : K) : Submodule (ZMod 2) (K × K) :=
      { carrier := {p : K × K | p.2 = lam * p.1}
        add_mem' := fun {p q} hp hq ↦ by
          change p.2 + q.2 = lam * (p.1 + q.1)
          rw [show p.2 = lam * p.1 from hp, show q.2 = lam * q.1 from hq, mul_add]
        zero_mem' := by simp
        smul_mem' := fun r {p} hp ↦ by
          change r • p.2 = lam * (r • p.1)
          rw [show p.2 = lam * p.1 from hp, Algebra.mul_smul_comm] }
    let vertSub : Submodule (ZMod 2) (K × K) :=
      { carrier := {p : K × K | p.1 = 0}
        add_mem' := fun {p q} hp hq ↦ by
          change p.1 + q.1 = 0
          rw [show p.1 = 0 from hp, show q.1 = 0 from hq, add_zero]
        zero_mem' := rfl
        smul_mem' := fun r {p} hp ↦ by
          change r • p.1 = 0
          rw [show p.1 = 0 from hp, smul_zero] }
    let pullSub (S : Submodule (ZMod 2) (K × K)) : Submodule (ZMod 2) (PhaseSpace n) :=
      (((S.map ψ.toLinearMap).prod (⊤ : Submodule (ZMod 2) (Fin m → ZMod 2))).comap
        e.toLinearMap).map V.subtype
    have hpull_le : ∀ S, pullSub S ≤ V := by
      rintro S _ ⟨x, _, rfl⟩; exact x.2
    have hpull_iso : ∀ S : Submodule (ZMod 2) (K × K),
        (∀ p ∈ S, ∀ q ∈ S, p.1 * q.2 + p.2 * q.1 = 0) → IsIsotropic (pullSub S) := by
      intro S hS
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      change sympInner x.1 y.1 = 0
      rw [hsymp x y]
      have hxS : (e x).1 ∈ S.map ψ.toLinearMap := hx.1
      have hyS : (e y).1 ∈ S.map ψ.toLinearMap := hy.1
      obtain ⟨p, hp, hpx⟩ := hxS
      obtain ⟨q, hq, hqy⟩ := hyS
      rw [← hpx, ← hqy]
      change sympInner (ψ p) (ψ q) = 0
      rw [hψ_symp, hS p hp q hq, map_zero]
    let enumK : Fin (2 ^ k) ≃ K := (Fintype.equivFinOfCardEq hcardK).symm
    let L : Fin (2 ^ k + 1) → Submodule (ZMod 2) (PhaseSpace n) :=
      Fin.lastCases (pullSub vertSub) fun i ↦ pullSub (slopeSub (enumK i))
    refine ⟨L, fun i ↦ ?_, fun x hx ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [L, Fin.lastCases_last]
        exact ⟨hpull_le vertSub, hpull_iso vertSub fun p hp q hq ↦ by
          have hp0 : p.1 = 0 := hp; have hq0 : q.1 = 0 := hq; simp [hp0, hq0]⟩
      · simp only [L, Fin.lastCases_castSucc]
        refine ⟨hpull_le _, hpull_iso _ fun p hp q hq ↦ ?_⟩
        have hp' : p.2 = enumK j * p.1 := hp
        have hq' : q.2 = enumK j * q.1 := hq
        rw [hp', hq']
        have heq : p.1 * (enumK j * q.1) = enumK j * p.1 * q.1 := by ring
        rw [heq, CharTwo.add_self_eq_zero]
    · set p : K × K := ψ.symm (e ⟨x, hx⟩).1
      by_cases hp1 : p.1 = 0
      · refine ⟨Fin.last (2 ^ k), ?_⟩
        simp only [L, Fin.lastCases_last]
        refine ⟨⟨x, hx⟩, ⟨⟨p, hp1, by simp [p]⟩, trivial⟩, rfl⟩
      · let lam : K := p.2 * p.1⁻¹
        let j : Fin (2 ^ k) := enumK.symm lam
        refine ⟨j.castSucc, ?_⟩
        simp only [L, Fin.lastCases_castSucc]
        have hmem_slope : p ∈ slopeSub (enumK j) := by
          change p.2 = enumK j * p.1
          simp only [j, Equiv.apply_symm_apply, lam, mul_assoc, inv_mul_cancel₀ hp1, mul_one]
        exact ⟨⟨x, hx⟩, ⟨⟨p, hmem_slope, by simp [p]⟩, trivial⟩, rfl⟩

end IsotropicCover

end Papers.arxiv_2410_21811
