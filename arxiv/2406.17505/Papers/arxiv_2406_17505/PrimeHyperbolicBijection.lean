module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulin Gong, Wenbo Li, Shiping Liu,
   "Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
   regular graphs", arXiv:2406.17505 (v3), https://arxiv.org/abs/2406.17505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17505.PrimeCircuits
public import Papers.arxiv_2406_17505.TreeQuotients
public import TauCeti.GroupTheory.GTree.Basic

import PaperLib.GroupTheory.BassSerre.Axis
import Mathlib.Tactic.Group
import Papers.arxiv_2406_17505.Circuits

/-!
# Primitive Hyperbolic Conjugacy Classes and Bijection with Prime Circuits

This module formalizes the Bass–Serre bijection underlying Section 5.3 (`main.tex:763`) of
Gong, Li, and Liu (*Discrete trace formulas and holomorphic functional calculus for the adjacency
matrix of regular graphs*, `arXiv:2406.17505v3`) under standard Lean axioms:

- Primitive hyperbolic elements (`IsPrimitiveHyperbolic`), conjugacy equivalence
  `HyperbolicConj` (`hyperbolicConjSetoid`), conjugacy classes `PrimeHyperbolicClass`
  ($\mathcal{P}_G$), and translation length `hyperbolicClassLength` ($v(\rho)$).
- Projection of minimal-axis translation segments to prime circuits (`circuitFromMinSet`) and
  unique circuit lifting (`lift_circuit_to_hyperbolic`).
- The canonical length-preserving equivalence
  `primeHyperbolicClassEquivPrimeCircuitClass : PrimeHyperbolicClass G T ≃ PrimeCircuitClass X`
  and `classLength_primeHyperbolicClassEquivPrimeCircuitClass`.
-/

public section

namespace Papers.arxiv_2406_17505

open TauCeti TauCeti.SerreGraph

section PrimeHyperbolicDefs

/-- Primitivity of a hyperbolic element `g : G`: `g` is hyperbolic and not a proper positive
power $h^k$ ($k \ge 2$) in $G$. -/
@[expose] def IsPrimitiveHyperbolic {G : Type*} [Group G] (T : GTree G) (g : G) : Prop :=
  T.IsHyperbolic g ∧ ∀ (h : G) (k : ℕ), 1 ≤ k → h ^ k = g → k = 1

/-- Definitional unfolding of `IsPrimitiveHyperbolic`. -/
theorem isPrimitiveHyperbolic_def {G : Type*} [Group G] (T : GTree G) (g : G) :
    IsPrimitiveHyperbolic T g ↔
      T.IsHyperbolic g ∧ ∀ (h : G) (k : ℕ), 1 ≤ k → h ^ k = g → k = 1 :=
  Iff.rfl

/-- Characterization of `IsPrimitiveHyperbolic` over arbitrary integer exponents. -/
theorem isPrimitiveHyperbolic_iff_zpow {G : Type*} [Group G] (T : GTree G) (g : G) :
    IsPrimitiveHyperbolic T g ↔
      T.IsHyperbolic g ∧ ∀ (h : G) (k : ℤ), h ^ k = g → k.natAbs = 1 := by
  refine ⟨fun ⟨hg, hprim⟩ ↦ ⟨hg, fun h k hk ↦ ?_⟩, fun ⟨hg, hz⟩ ↦ ⟨hg, fun h k hk heq ↦ ?_⟩⟩
  · have hpos : 0 < T.translationLength g := T.translationLength_pos_iff.mpr hg
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [zpow_zero] at hk
      rw [← hk, T.translationLength_one] at hpos
      exact absurd hpos (lt_irrefl 0)
    by_cases hnonneg : 0 ≤ k
    · lift k to ℕ using hnonneg
      rw [zpow_natCast] at hk
      have hk1 : 1 ≤ k := by omega
      have := hprim h k hk1 hk
      simpa using this
    · lift (-k) to ℕ using (by omega) with m hm
      have hk_eq : k = -(m : ℤ) := by omega
      rw [hk_eq, zpow_neg, zpow_natCast, ← inv_pow] at hk
      have hm1 : 1 ≤ m := by omega
      have := hprim h⁻¹ m hm1 hk
      omega
  · simpa using hz h (k : ℤ) (by simpa using heq)

/-- Conjugation preserves `IsPrimitiveHyperbolic`. -/
theorem isPrimitiveHyperbolic_conj_iff {G : Type*} [Group G] (T : GTree G) (g x : G) :
    IsPrimitiveHyperbolic T (x * g * x⁻¹) ↔ IsPrimitiveHyperbolic T g := by
  suffices h : ∀ a y : G, IsPrimitiveHyperbolic T a → IsPrimitiveHyperbolic T (y * a * y⁻¹) from
    ⟨fun hconj ↦ by
      have hback := h (x * g * x⁻¹) x⁻¹ hconj
      simpa [mul_assoc] using hback, h g x⟩
  intro a y ⟨ha, hprim⟩
  refine ⟨(T.isHyperbolic_conj_iff).mpr ha, fun h k hk hpow ↦ ?_⟩
  apply hprim (y⁻¹ * h * y) k hk
  rw [show y⁻¹ * h * y = y⁻¹ * h * (y⁻¹)⁻¹ by rw [inv_inv], conj_pow, hpow]
  group

/-- The subtype of primitive hyperbolic elements in `G` acting on `T`. -/
abbrev PrimeHyperbolic (G : Type*) [Group G] (T : GTree G) : Type _ :=
  {g : G // IsPrimitiveHyperbolic T g}

/-- Conjugacy equivalence relation on `PrimeHyperbolic G T`. -/
@[expose] def HyperbolicConj (G : Type*) [Group G] (T : GTree G)
    (ρ₁ ρ₂ : PrimeHyperbolic G T) : Prop :=
  IsConj ρ₁.1 ρ₂.1

/-- Setoid of primitive hyperbolic elements modulo conjugacy in `G`. -/
@[expose] def hyperbolicConjSetoid (G : Type*) [Group G] (T : GTree G) :
    Setoid (PrimeHyperbolic G T) where
  r := HyperbolicConj G T
  iseqv :=
    ⟨fun _ ↦ IsConj.refl _,
     fun h ↦ IsConj.symm h,
     fun h₁ h₂ ↦ IsConj.trans h₁ h₂⟩

/-- The type $\mathcal{P}_G$ of conjugacy classes of primitive hyperbolic elements in $G$. -/
abbrev PrimeHyperbolicClass (G : Type*) [Group G] (T : GTree G) : Type _ :=
  Quotient (hyperbolicConjSetoid G T)

/-- Translation length $v(\rho)$ of a primitive hyperbolic conjugacy class
$\rho \in \mathcal{P}_G$. -/
@[expose] noncomputable def hyperbolicClassLength {G : Type*} [Group G] {T : GTree G}
    (ρ : PrimeHyperbolicClass G T) : ℕ :=
  Quotient.lift (fun g : PrimeHyperbolic G T ↦ T.translationLength g.1)
    (fun g₁ g₂ (h : IsConj g₁.1 g₂.1) ↦ by
      obtain ⟨c, hc⟩ := isConj_iff.mp h
      rw [← hc]
      exact (T.translationLength_conj g₁.1 c).symm)
    ρ

/-- Value of `hyperbolicClassLength` on a conjugacy class representative. -/
@[simp] theorem hyperbolicClassLength_mk {G : Type*} [Group G] {T : GTree G}
    (g : PrimeHyperbolic G T) :
    hyperbolicClassLength (Quotient.mk (hyperbolicConjSetoid G T) g) =
      T.translationLength g.1 := rfl

/-- Every primitive hyperbolic conjugacy class has translation length at least `1`. -/
theorem hyperbolicClassLength_pos {G : Type*} [Group G] {T : GTree G}
    (ρ : PrimeHyperbolicClass G T) : 1 ≤ hyperbolicClassLength ρ :=
  Quotient.inductionOn ρ fun g ↦ T.translationLength_pos_iff.mpr g.2.1

end PrimeHyperbolicDefs

section BijectionProofs

private lemma circuitDarts_circuitCast_eq {Γ : SerreGraph} {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (γ : Circuit Γ r₁) : circuitDarts (circuitCast h γ) = circuitDarts γ := by
  subst h; rfl

private lemma isPrimeCircuit_circuitCast_iff {Γ : SerreGraph} {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (γ : Circuit Γ r₁) : IsPrimeCircuit (circuitCast h γ) ↔ IsPrimeCircuit γ := by
  subst h; rfl

private lemma reducedPath_comp_of_dist_add_aux {Γ : SerreGraph} (hT : Γ.IsTree) {u v w : Γ.V}
    (p : Γ.Path u v) (hp : Path.IsReduced Γ p)
    (q : Γ.Path v w) (hq : Path.IsReduced Γ q)
    (hdist : Γ.dist u v + Γ.dist v w = Γ.dist u w) :
    p.comp q = hT.reducedPath u w := by
  apply hT.eq_reducedPath_of_isReduced
  rw [Path.isReduced_comp_iff]
  refine ⟨hp, hq, fun e he f hf hfe ↦ ?_⟩
  have hlast_qrev : Γ.rev f ∈ (Path.darts Γ q.reverse).getLast? := by
    rw [Path.darts_reverse]
    cases hdl : Path.darts Γ q with
    | nil => rw [hdl] at hf; simp at hf
    | cons d ds =>
      rw [hdl, List.head?_cons, Option.mem_def, Option.some.injEq] at hf
      subst hf
      simp [List.reverse_cons, List.map_append]
  cases p with
  | nil => rw [Path.darts_nil] at he; simp at he
  | @cons b v' p' eHom =>
    have he₁ : eHom.1 = e := by
      rw [Path.darts_cons, List.getLast?_concat, Option.mem_def, Option.some.injEq] at he
      exact he
    have hb_eq : b = Γ.src e := by
      rw [← he₁]; exact eHom.2.1.symm
    have hdu : Γ.dist u b ≤ p'.length := Γ.dist_le_length p'
    have hp_len : p'.length + 1 = Γ.dist u v := by
      rw [← hT.length_reducedPath_eq_dist u v, ← hT.eq_reducedPath_of_isReduced hp,
        Quiver.Path.length_cons]
    have hq_len : q.length = Γ.dist v w := by
      rw [← hT.length_reducedPath_eq_dist v w, ← hT.eq_reducedPath_of_isReduced hq]
    have hq_pos : 1 ≤ q.length := by
      cases q with
      | nil => rw [Path.darts_nil] at hf; simp at hf
      | cons _ _ => simp
    have hdw : Γ.dist w b ≤ q.length - 1 := by
      generalize hqr : q.reverse = qr at *
      cases qr with
      | nil =>
        have hq_nil : q = Quiver.Path.nil := by simpa using congrArg Quiver.Path.reverse hqr
        rw [hq_nil, Path.darts_nil] at hf
        simp at hf
      | @cons c v'' q' gHom =>
        rw [Path.darts_cons, List.getLast?_concat, Option.mem_def, Option.some.injEq]
          at hlast_qrev
        have hc_eq : c = b := by
          calc c = Γ.src gHom.1 := gHom.2.1.symm
            _ = Γ.src (Γ.rev f) := by rw [hlast_qrev]
            _ = Γ.src e := by rw [hfe, Γ.rev_rev]
            _ = b := hb_eq.symm
        have hlen_q' : q'.length = q.length - 1 := by
          have := congrArg Quiver.Path.length hqr
          rw [Quiver.Path.length_reverse, Quiver.Path.length_cons] at this
          omega
        subst hc_eq
        exact (Γ.dist_le_length q').trans_eq hlen_q'
    have hdw' : Γ.dist b w ≤ q.length - 1 := by rwa [Γ.dist_comm]
    have htri := Γ.dist_triangle (hT.nonempty_path u b) (hT.nonempty_path b w)
    omega

private lemma reducedPath_comp_of_dist_add {Γ : SerreGraph} (hT : Γ.IsTree) {u v w : Γ.V}
    (hdist : Γ.dist u v + Γ.dist v w = Γ.dist u w) :
    (hT.reducedPath u v).comp (hT.reducedPath v w) = hT.reducedPath u w :=
  reducedPath_comp_of_dist_add_aux hT _ (hT.reducedPath_isReduced u v)
    _ (hT.reducedPath_isReduced v w) hdist

private lemma isCircuitList_project_from_minSet {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) {g : G} (hg : T.IsHyperbolic g)
    {x : T.V} (hx : x ∈ T.minSet g) :
    IsCircuitList (gTreeQuotient T)
      ((Path.darts T.toSerreGraph (T.isTree.reducedPath x (g • x))).map
        (gTreeQuotientHom T).mapE) := by
  let X := gTreeQuotient T
  let π := gTreeQuotientHom T
  let p := T.isTree.reducedPath x (g • x)
  let E := Path.darts T.toSerreGraph p
  let D := E.map π.mapE
  have hlen_pos : 0 < p.length := by
    rw [T.isTree.length_reducedPath_eq_dist, T.mem_minSet_iff.mp hx]
    exact T.translationLength_pos_iff.mpr hg
  have hE_ne : E ≠ [] :=
    List.ne_nil_of_length_pos (by simpa [E, Path.length_darts] using hlen_pos)
  have hD_ne : D ≠ [] := fun h0 ↦ hE_ne (List.map_eq_nil_iff.mp h0)
  have hred_proj : Path.IsReduced X (π.toPrefunctor.mapPath p) :=
    isReduced_mapPath_of_free hfree p (T.isTree.reducedPath_isReduced x (g • x))
  have hch_darts := (Path.isReduced_iff_isChain _ _).mp hred_proj
  rw [Hom.darts_mapPath] at hch_darts
  have hwalk := isWalkChain_darts (π.toPrefunctor.mapPath p)
  rw [Hom.darts_mapPath] at hwalk
  have hchain : D.IsChain fun a b ↦ X.tgt a = X.src b ∧ b ≠ X.rev a :=
    List.isChain_iff_getElem.mpr fun i hi ↦
      ⟨List.isChain_iff_getElem.mp hwalk i hi, List.isChain_iff_getElem.mp hch_darts i hi⟩
  have hhead_E : E.head hE_ne ∈ E.head? := List.head_mem_head? hE_ne
  have hlast_E : E.getLast hE_ne ∈ E.getLast? := List.getLast_mem_getLast? hE_ne
  have hhead_D : D.head? = some (π.mapE (E.head hE_ne)) := by
    simp [D, List.head?_map, List.head?_eq_some_head hE_ne]
  have hlast_D : D.getLast? = some (π.mapE (E.getLast hE_ne)) := by
    simp [D, List.getLast?_map, List.getLast?_eq_some_getLast hE_ne]
  refine ⟨⟨hD_ne, hchain, fun a ha b hb ↦ ?_⟩, fun a ha b hb ↦ ?_⟩
  · rw [hhead_D, Option.mem_def, Option.some.injEq] at ha
    rw [hlast_D, Option.mem_def, Option.some.injEq] at hb
    subst ha hb
    change X.tgt (π.mapE (E.getLast hE_ne)) = X.src (π.mapE (E.head hE_ne))
    rw [π.map_tgt, π.map_src,
      Path.tgt_eq_of_mem_getLast?_darts T.toSerreGraph p hlast_E,
      Path.src_eq_of_mem_head?_darts T.toSerreGraph p hhead_E,
      quotientHom_mapV_smul]
  · rw [hhead_D, Option.mem_def, Option.some.injEq] at ha
    rw [hlast_D, Option.mem_def, Option.some.injEq] at hb
    subst ha hb
    intro hrev
    rw [← π.map_rev] at hrev
    obtain ⟨k, hk⟩ := (quotientHom_mapE_eq_iff T).mp hrev
    have hkx : k • x = g • x := by
      calc k • x = k • T.src (E.head hE_ne) := by
            rw [Path.src_eq_of_mem_head?_darts T.toSerreGraph p hhead_E]
        _ = T.src (k • E.head hE_ne) := (T.src_smul k _).symm
        _ = T.src (T.rev (E.getLast hE_ne)) := by rw [hk]
        _ = T.tgt (E.getLast hE_ne) := T.src_rev _
        _ = g • x := Path.tgt_eq_of_mem_getLast?_darts T.toSerreGraph p hlast_E
    have hk_eq_g : k = g := by
      have hfix : (g⁻¹ * k) • x = x := by rw [mul_smul, hkx, inv_smul_smul]
      have h1 := hfree (g⁻¹ * k) x hfix
      calc k = g * (g⁻¹ * k) := by group
        _ = g * 1 := by rw [h1]
        _ = g := mul_one g
    subst hk_eq_g
    exact T.mem_minSet_iff_no_backtrack.mp hx _ hlast_E _ hhead_E hk

private noncomputable def circuitFromMinSet {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) {g : G} (hg : T.IsHyperbolic g)
    {x : T.V} (hx : x ∈ T.minSet g) :
    Circuit (gTreeQuotient T) (T.translationLength g) :=
  circuitOfDarts
    ((Path.darts T.toSerreGraph (T.isTree.reducedPath x (g • x))).map (gTreeQuotientHom T).mapE)
    (by
      rw [List.length_map, Path.length_darts, T.isTree.length_reducedPath_eq_dist,
        T.mem_minSet_iff.mp hx])
    (isCircuitList_project_from_minSet hfree hg hx)

@[simp] private lemma circuitDarts_circuitFromMinSet {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) {g : G} (hg : T.IsHyperbolic g)
    {x : T.V} (hx : x ∈ T.minSet g) :
    circuitDarts (circuitFromMinSet hfree hg hx) =
      (Path.darts T.toSerreGraph (T.isTree.reducedPath x (g • x))).map
        (gTreeQuotientHom T).mapE :=
  circuitDarts_circuitOfDarts _ _ _

private lemma axisSeg_split {G : Type*} [Group G] {T : GTree G} {g : G} (hg : T.IsHyperbolic g)
    (m : ℤ) (a b : ℕ) :
    Path.darts T.toSerreGraph (T.isTree.reducedPath (hg.axisEquiv m).1
        (hg.axisEquiv (m + a + b)).1) =
      Path.darts T.toSerreGraph (T.isTree.reducedPath (hg.axisEquiv m).1
          (hg.axisEquiv (m + a)).1) ++
        Path.darts T.toSerreGraph (T.isTree.reducedPath (hg.axisEquiv (m + a)).1
          (hg.axisEquiv (m + a + b)).1) := by
  rw [← Path.darts_comp]
  congr 1
  symm
  refine reducedPath_comp_of_dist_add T.isTree ?_
  rw [hg.dist_axisEquiv, hg.dist_axisEquiv, hg.dist_axisEquiv]
  omega

private lemma mapE_axisSeg_shift_L {G : Type*} [Group G] {T : GTree G} {g : G}
    (hg : T.IsHyperbolic g) (m : ℤ) (n : ℕ) :
    (Path.darts T.toSerreGraph (T.isTree.reducedPath
        (hg.axisEquiv (m + T.translationLength g)).1
        (hg.axisEquiv (m + n + T.translationLength g)).1)).map (gTreeQuotientHom T).mapE =
      (Path.darts T.toSerreGraph (T.isTree.reducedPath (hg.axisEquiv m).1
        (hg.axisEquiv (m + n)).1)).map (gTreeQuotientHom T).mapE := by
  rw [← hg.smul_axisEquiv m, ← hg.smul_axisEquiv (m + n), T.darts_reducedPath_smul,
    List.map_map]
  exact List.map_congr_left fun e _ ↦ quotientHom_mapE_smul T g e

private lemma mapE_axis_rotate {G : Type*} [Group G] {T : GTree G} {g : G}
    (hg : T.IsHyperbolic g) (m : ℤ) :
    (Path.darts T.toSerreGraph (T.isTree.reducedPath (hg.axisEquiv m).1
        (g • (hg.axisEquiv m).1))).map (gTreeQuotientHom T).mapE =
      ((Path.darts T.toSerreGraph (T.isTree.reducedPath (hg.axisEquiv 0).1
          (g • (hg.axisEquiv 0).1))).map (gTreeQuotientHom T).mapE).rotate
        (m % (T.translationLength g : ℤ)).toNat := by
  set L : ℕ := T.translationLength g
  have hL_pos : 0 < L := T.translationLength_pos_iff.mpr hg
  have hL_ne : (L : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hL_pos.ne'
  set k : ℤ := m / (L : ℤ)
  set r : ℕ := (m % (L : ℤ)).toNat
  have hr_ge : 0 ≤ m % (L : ℤ) := Int.emod_nonneg m hL_ne
  have hr_lt : r < L := by
    have hlt := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hL_pos)
    omega
  have hm_eq : m = (r : ℤ) + k * (L : ℤ) := by
    have h := Int.mul_ediv_add_emod m (L : ℤ)
    rw [mul_comm (L : ℤ) k] at h
    omega
  have hm_smul : (hg.axisEquiv m).1 = g ^ k • (hg.axisEquiv (r : ℤ)).1 := by
    rw [hm_eq, hg.zpow_smul_axisEquiv]
  have hgm_smul : g • (hg.axisEquiv m).1 = g ^ k • (g • (hg.axisEquiv (r : ℤ)).1) := by
    rw [hm_smul, ← mul_smul, ← mul_smul, show g * g ^ k = g ^ k * g from (Commute.self_zpow g k)]
  have hdrop_gk :
      (Path.darts T.toSerreGraph (T.isTree.reducedPath (hg.axisEquiv m).1
          (g • (hg.axisEquiv m).1))).map (gTreeQuotientHom T).mapE =
        (Path.darts T.toSerreGraph (T.isTree.reducedPath (hg.axisEquiv (r : ℤ)).1
          (g • (hg.axisEquiv (r : ℤ)).1))).map (gTreeQuotientHom T).mapE := by
    rw [hgm_smul, hm_smul, T.darts_reducedPath_smul, List.map_map]
    exact List.map_congr_left fun e _ ↦ quotientHom_mapE_smul T (g ^ k) e
  rw [hdrop_gk, hg.smul_axisEquiv (r : ℤ), hg.smul_axisEquiv 0, zero_add]
  have hsplit0 := axisSeg_split hg 0 r (L - r)
  rw [zero_add, show (r : ℤ) + ((L - r : ℕ) : ℤ) = (L : ℤ) by omega] at hsplit0
  have hsplitr := axisSeg_split hg r (L - r) r
  rw [show (r : ℤ) + ((L - r : ℕ) : ℤ) = (L : ℤ) by omega,
    show (L : ℤ) + (r : ℤ) = (r : ℤ) + (L : ℤ) by ring] at hsplitr
  let A := (Path.darts T.toSerreGraph (T.isTree.reducedPath (hg.axisEquiv 0).1
    (hg.axisEquiv (r : ℤ)).1)).map (gTreeQuotientHom T).mapE
  let B := (Path.darts T.toSerreGraph (T.isTree.reducedPath (hg.axisEquiv (r : ℤ)).1
    (hg.axisEquiv (L : ℤ)).1)).map (gTreeQuotientHom T).mapE
  have hA_len : A.length = r := by
    simp [A, Path.length_darts, T.isTree.length_reducedPath_eq_dist, hg.dist_axisEquiv]
  have hC_eq_A := mapE_axisSeg_shift_L hg 0 r
  change (Path.darts T.toSerreGraph (T.isTree.reducedPath
      (hg.axisEquiv (0 + (L : ℤ))).1
      (hg.axisEquiv (0 + (r : ℤ) + (L : ℤ))).1)).map (gTreeQuotientHom T).mapE =
    (Path.darts T.toSerreGraph (T.isTree.reducedPath (hg.axisEquiv 0).1
      (hg.axisEquiv (0 + (r : ℤ))).1)).map (gTreeQuotientHom T).mapE at hC_eq_A
  rw [zero_add, zero_add] at hC_eq_A
  rw [hsplitr, List.map_append, hC_eq_A, hsplit0, List.map_append]
  change B ++ A = (A ++ B).rotate r
  rw [← hA_len, List.rotate_append_length_eq]

private lemma mapE_axis_rotate_add {G : Type*} [Group G] {T : GTree G} {g : G}
    (hg : T.IsHyperbolic g) (k : ℤ) (m : ℕ) :
    (Path.darts T.toSerreGraph (T.isTree.reducedPath (hg.axisEquiv (k + (m : ℤ))).1
        (g • (hg.axisEquiv (k + (m : ℤ))).1))).map (gTreeQuotientHom T).mapE =
      ((Path.darts T.toSerreGraph (T.isTree.reducedPath (hg.axisEquiv k).1
          (g • (hg.axisEquiv k).1))).map (gTreeQuotientHom T).mapE).rotate m := by
  set L : ℕ := T.translationLength g
  have hL_pos : 0 < L := T.translationLength_pos_iff.mpr hg
  have hL_ne : (L : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hL_pos.ne'
  let D0 := (Path.darts T.toSerreGraph (T.isTree.reducedPath (hg.axisEquiv 0).1
    (g • (hg.axisEquiv 0).1))).map (gTreeQuotientHom T).mapE
  have hD0_len : D0.length = L := by
    dsimp [D0]
    rw [List.length_map, Path.length_darts, T.isTree.length_reducedPath_eq_dist,
      T.mem_minSet_iff.mp (hg.axisEquiv 0).2]
  have hmod_ge : 0 ≤ k % (L : ℤ) := Int.emod_nonneg k hL_ne
  have hkm_ge : 0 ≤ (k + (m : ℤ)) % (L : ℤ) := Int.emod_nonneg (k + (m : ℤ)) hL_ne
  have hmod_int : ((k + (m : ℤ)) % (L : ℤ)).toNat = ((k % (L : ℤ)).toNat + m) % L := by
    zify
    rw [Int.toNat_of_nonneg hkm_ge, Int.toNat_of_nonneg hmod_ge]
    symm
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  rw [mapE_axis_rotate hg (k + (m : ℤ)), mapE_axis_rotate hg k, List.rotate_rotate]
  change D0.rotate ((k + (m : ℤ)) % (L : ℤ)).toNat =
    D0.rotate ((k % (L : ℤ)).toNat + m)
  rw [hmod_int, ← hD0_len, List.rotate_mod]

private lemma circuitFromMinSet_rotate_of_mem_minSet {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) {g : G} (hg : T.IsHyperbolic g)
    {x : T.V} (hx : x ∈ T.minSet g) :
    ∃ m : ℕ, (circuitDarts (circuitFromMinSet hfree hg (hg.axisEquiv 0).2)).rotate m =
      circuitDarts (circuitFromMinSet hfree hg hx) := by
  let m : ℤ := hg.axisEquiv.symm ⟨x, hx⟩
  have hm : (hg.axisEquiv m).1 = x :=
    congrArg Subtype.val (hg.axisEquiv.apply_symm_apply ⟨x, hx⟩)
  refine ⟨(m % (T.translationLength g : ℤ)).toNat, ?_⟩
  rw [circuitDarts_circuitFromMinSet, circuitDarts_circuitFromMinSet, ← hm]
  exact (mapE_axis_rotate hg m).symm

private lemma hyperbolic_conj_of_same_projected_darts {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) {g₁ g₂ : G} (hg₁ : T.IsHyperbolic g₁)
    (hg₂ : T.IsHyperbolic g₂) {x₁ x₂ : T.V} (hx₁ : x₁ ∈ T.minSet g₁) (hx₂ : x₂ ∈ T.minSet g₂)
    (heq : (Path.darts T.toSerreGraph (T.isTree.reducedPath x₁ (g₁ • x₁))).map
        (gTreeQuotientHom T).mapE =
      (Path.darts T.toSerreGraph (T.isTree.reducedPath x₂ (g₂ • x₂))).map
        (gTreeQuotientHom T).mapE) :
    IsConj g₁ g₂ := by
  have hne₁ : Path.darts T.toSerreGraph (T.isTree.reducedPath x₁ (g₁ • x₁)) ≠ [] :=
    List.ne_nil_of_length_pos (by
      rw [Path.length_darts, T.isTree.length_reducedPath_eq_dist, T.mem_minSet_iff.mp hx₁]
      exact T.translationLength_pos_iff.mpr hg₁)
  have hne₂ : Path.darts T.toSerreGraph (T.isTree.reducedPath x₂ (g₂ • x₂)) ≠ [] :=
    List.ne_nil_of_length_pos (by
      rw [Path.length_darts, T.isTree.length_reducedPath_eq_dist, T.mem_minSet_iff.mp hx₂]
      exact T.translationLength_pos_iff.mpr hg₂)
  have hv : (gTreeQuotientHom T).mapV x₁ = (gTreeQuotientHom T).mapV x₂ := by
    have h1 := Path.src_eq_of_mem_head?_darts T.toSerreGraph
      (T.isTree.reducedPath x₁ (g₁ • x₁)) (List.head_mem_head? hne₁)
    have h2 := Path.src_eq_of_mem_head?_darts T.toSerreGraph
      (T.isTree.reducedPath x₂ (g₂ • x₂)) (List.head_mem_head? hne₂)
    rw [← h1, ← h2, ← (gTreeQuotientHom T).map_src, ← (gTreeQuotientHom T).map_src]
    have hhead := congrArg List.head? heq
    rw [List.head?_map, List.head?_map, List.head?_eq_some_head hne₁,
      List.head?_eq_some_head hne₂, Option.map_some, Option.map_some, Option.some.injEq] at hhead
    rw [hhead]
  obtain ⟨k, hk⟩ := (quotientHom_mapV_eq_iff T).mp hv
  have hmap_k : (Path.darts T.toSerreGraph
        (T.isTree.reducedPath (k • x₁) (k • (g₁ • x₁)))).map (gTreeQuotientHom T).mapE =
      (Path.darts T.toSerreGraph (T.isTree.reducedPath x₂ (g₂ • x₂))).map
        (gTreeQuotientHom T).mapE := by
    rw [T.darts_reducedPath_smul, List.map_map, ← heq]
    exact List.map_congr_left fun e _ ↦ quotientHom_mapE_smul T k e
  have hpath := path_unique_lift hfree
    ((T.isTree.reducedPath (k • x₁) (k • (g₁ • x₁))).cast hk rfl)
    (T.isTree.reducedPath x₂ (g₂ • x₂))
    (by simpa [Path.darts_cast] using hmap_k)
  refine isConj_iff.mpr ⟨k, ?_⟩
  have hgx : g₂ • x₂ = (k * g₁ * k⁻¹) • x₂ := by
    calc g₂ • x₂ = k • (g₁ • x₁) := hpath.1.symm
      _ = k • (g₁ • (k⁻¹ • x₂)) := by rw [← hk, inv_smul_smul]
      _ = (k * g₁ * k⁻¹) • x₂ := by simp [mul_smul]
  have hfix : ((k * g₁ * k⁻¹)⁻¹ * g₂) • x₂ = x₂ := by
    rw [mul_smul, hgx, inv_smul_smul]
  have h1 := hfree _ x₂ hfix
  calc k * g₁ * k⁻¹ = (k * g₁ * k⁻¹) * ((k * g₁ * k⁻¹)⁻¹ * g₂) := by rw [h1, mul_one]
    _ = g₂ := by group

private lemma circuitFromMinSet_equiv_of_conj {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) {g₁ g₂ : G} (hg₁ : T.IsHyperbolic g₁)
    (hg₂ : T.IsHyperbolic g₂) (hconj : IsConj g₁ g₂) :
    ∃ m : ℕ, (circuitDarts (circuitFromMinSet hfree hg₁ (hg₁.axisEquiv 0).2)).rotate m =
      circuitDarts (circuitFromMinSet hfree hg₂ (hg₂.axisEquiv 0).2) := by
  obtain ⟨k, rfl⟩ := isConj_iff.mp hconj
  have hx' : k • (hg₁.axisEquiv 0).1 ∈ T.minSet (k * g₁ * k⁻¹) := by
    rw [T.minSet_conj]; exact Set.smul_mem_smul_set (hg₁.axisEquiv 0).2
  obtain ⟨m, hm⟩ := circuitFromMinSet_rotate_of_mem_minSet hfree hg₂ hx'
  have h1_eq : circuitDarts (circuitFromMinSet hfree hg₂ hx') =
      circuitDarts (circuitFromMinSet hfree hg₁ (hg₁.axisEquiv 0).2) := by
    rw [circuitDarts_circuitFromMinSet, circuitDarts_circuitFromMinSet]
    have hsmul :
        (k * g₁ * k⁻¹) • (k • (hg₁.axisEquiv 0).1) = k • (g₁ • (hg₁.axisEquiv 0).1) := by
      simp [mul_smul]
    rw [hsmul, T.darts_reducedPath_smul, List.map_map]
    exact List.map_congr_left fun e _ ↦ quotientHom_mapE_smul T k e
  rw [h1_eq] at hm
  refine ⟨(circuitDarts (circuitFromMinSet hfree hg₁ (hg₁.axisEquiv 0).2)).length -
    m % (circuitDarts (circuitFromMinSet hfree hg₁ (hg₁.axisEquiv 0).2)).length, ?_⟩
  exact (List.rotate_eq_iff.mp hm).symm

private structure CircuitLift {G : Type*} [Group G] (T : GTree G) {r : ℕ}
    (γ : Circuit (gTreeQuotient T) r) where
  base : T.V
  elem : G
  hyp : T.IsHyperbolic elem
  memMin : base ∈ T.minSet elem
  transLen : T.translationLength elem = r
  dartsEq : (Path.darts T.toSerreGraph (T.isTree.reducedPath base (elem • base))).map
    (gTreeQuotientHom T).mapE = circuitDarts γ

private lemma lift_circuit_to_hyperbolic {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) {r : ℕ} (γ : Circuit (gTreeQuotient T) r) :
    Nonempty (CircuitLift T γ) := by
  let X := gTreeQuotient T
  let π := gTreeQuotientHom T
  obtain ⟨x₀, hx₀⟩ := quotientHom_mapV_surjective T γ.base
  let q0 : X.Path (π.mapV x₀) (π.mapV x₀) := γ.walk.path.cast hx₀.symm hx₀.symm
  obtain ⟨x₁, p, hx₁, hdarts, hred⟩ := existsUnique_lift_path hfree x₀ q0
  have hp_red : Path.IsReduced T.toSerreGraph p := by
    apply hred
    rw [Path.isReduced_cast]
    exact γ.walk.isReduced
  have hdarts_q0 : Path.darts X q0 = circuitDarts γ := by
    rw [Path.darts_cast]; rfl
  rw [hdarts_q0] at hdarts
  have hv_eq : π.mapV x₀ = π.mapV x₁ := hx₁.symm
  obtain ⟨g, hg_pt⟩ := (quotientHom_mapV_eq_iff T).mp hv_eq
  have hg_ne : g ≠ 1 := by
    intro h1
    subst h1
    rw [one_smul] at hg_pt
    subst hg_pt
    have hnil := T.isTree.eq_nil_of_isReduced T.toSerreGraph p hp_red
    have hl := congrArg List.length hdarts
    rw [hnil, Path.darts_nil, List.map_nil, List.length_nil, length_circuitDarts] at hl
    have := γ.length_pos
    omega
  have hg : T.IsHyperbolic g := isHyperbolic_of_ne_one hfree hg_ne
  have hp_red_x₁ : p = T.isTree.reducedPath x₀ x₁ :=
    T.isTree.eq_reducedPath_of_isReduced hp_red
  have hdarts_g : (Path.darts T.toSerreGraph (T.isTree.reducedPath x₀ (g • x₀))).map π.mapE =
      circuitDarts γ := by
    rw [hg_pt, ← hp_red_x₁]
    exact hdarts
  have hx_min : x₀ ∈ T.minSet g := by
    rw [T.mem_minSet_iff_no_backtrack]
    intro e he f hf hrev
    have hD_head : π.mapE f ∈ (circuitDarts γ).head? := by
      rw [← hdarts_g, List.head?_map, hf]; rfl
    have hD_last : π.mapE e ∈ (circuitDarts γ).getLast? := by
      rw [← hdarts_g, List.getLast?_map, he]; rfl
    have hcyc := γ.cyclicallyReduced _ hD_head _ hD_last
    apply hcyc
    rw [← π.map_rev, ← quotientHom_mapE_smul T g f, hrev]
  have hlen_g : T.translationLength g = r := by
    rw [← T.mem_minSet_iff.mp hx_min, ← T.isTree.length_reducedPath_eq_dist,
      ← Path.length_darts, ← List.length_map π.mapE, hdarts_g, length_circuitDarts]
  exact ⟨⟨x₀, g, hg, hx_min, hlen_g, hdarts_g⟩⟩

private noncomputable def chooseCircuitLift {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) {r : ℕ} (γ : Circuit (gTreeQuotient T) r) :
    CircuitLift T γ :=
  Classical.choice (lift_circuit_to_hyperbolic hfree γ)

private lemma isWalkChain_flatMap_smul {G : Type*} [Group G] (T : GTree G) {x₀ : T.V}
    (h : G) {E₀ : List T.E} (hE₀_ne : E₀ ≠ [])
    (hE₀_ch : E₀.IsChain fun a b ↦ T.tgt a = T.src b)
    (hE₀_src : T.src (E₀.head hE₀_ne) = x₀)
    (hE₀_tgt : T.tgt (E₀.getLast hE₀_ne) = h • x₀) :
    ∀ m : ℕ, 1 ≤ m →
      let Em := (List.range m).flatMap fun i ↦ E₀.map (h ^ i • ·)
      ∃ hne : Em ≠ [],
        Em.IsChain (fun a b ↦ T.tgt a = T.src b) ∧
        T.src (Em.head hne) = x₀ ∧
        T.tgt (Em.getLast hne) = (h ^ m) • x₀ := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨by simpa using hE₀_ne, by simpa using hE₀_ch, by simpa using hE₀_src,
      by simpa using hE₀_tgt⟩
  | succ m hm ih =>
    obtain ⟨hne_m, hch_m, hsrc_m, htgt_m⟩ := ih
    let tail := E₀.map (h ^ m • ·)
    have htail_ne : tail ≠ [] := fun h0 ↦ hE₀_ne (List.map_eq_nil_iff.mp h0)
    have hEm_eq : (List.range (m + 1)).flatMap (fun i ↦ E₀.map (h ^ i • ·)) =
        (List.range m).flatMap (fun i ↦ E₀.map (h ^ i • ·)) ++ tail := by
      rw [List.range_succ, List.flatMap_append]; simp [tail]
    have htail_ch : tail.IsChain fun a b ↦ T.tgt a = T.src b :=
      List.isChain_map_of_isChain _ (fun a b hab ↦ by rw [T.tgt_smul, T.src_smul, hab]) hE₀_ch
    have htail_head : tail.head htail_ne = h ^ m • E₀.head hE₀_ne := by
      cases E₀ with
      | nil => exact absurd rfl hE₀_ne
      | cons a as => rfl
    have htail_last : tail.getLast htail_ne = h ^ m • E₀.getLast hE₀_ne := by
      rw [List.getLast_map]
    have hne_m1 : (List.range (m + 1)).flatMap (fun i ↦ E₀.map (h ^ i • ·)) ≠ [] := by
      rw [hEm_eq]; exact List.append_ne_nil_of_right_ne_nil _ htail_ne
    refine ⟨hne_m1, ?_, ?_, ?_⟩
    · rw [hEm_eq, List.isChain_append]
      refine ⟨hch_m, htail_ch, fun a ha b hb ↦ ?_⟩
      rw [List.getLast?_eq_some_getLast hne_m, Option.mem_def, Option.some.injEq] at ha
      rw [List.head?_eq_some_head htail_ne, Option.mem_def, Option.some.injEq] at hb
      subst ha hb
      rw [htgt_m, htail_head, T.src_smul, hE₀_src]
    · have hhd_opt : ((List.range (m + 1)).flatMap fun i ↦ E₀.map (h ^ i • ·)).head? =
          ((List.range m).flatMap fun i ↦ E₀.map (h ^ i • ·)).head? := by
        rw [hEm_eq, List.head?_append_of_ne_nil _ hne_m]
      have hhd_eq : ((List.range (m + 1)).flatMap fun i ↦ E₀.map (h ^ i • ·)).head hne_m1 =
          ((List.range m).flatMap fun i ↦ E₀.map (h ^ i • ·)).head hne_m :=
        Option.some.inj ((List.head?_eq_some_head hne_m1).symm.trans
          (hhd_opt.trans (List.head?_eq_some_head hne_m)))
      rw [hhd_eq]
      exact hsrc_m
    · have hlast_opt : ((List.range (m + 1)).flatMap fun i ↦ E₀.map (h ^ i • ·)).getLast? =
          tail.getLast? := by
        rw [hEm_eq, List.getLast?_append, List.getLast?_eq_some_getLast htail_ne, Option.some_or]
      have hlast_eq : ((List.range (m + 1)).flatMap fun i ↦ E₀.map (h ^ i • ·)).getLast hne_m1 =
          tail.getLast htail_ne :=
        Option.some.inj ((List.getLast?_eq_some_getLast hne_m1).symm.trans
          (hlast_opt.trans (List.getLast?_eq_some_getLast htail_ne)))
      rw [hlast_eq, htail_last, T.tgt_smul, hE₀_tgt, ← mul_smul, ← pow_succ]

private lemma isPrimeCircuit_circuitFromMinSet_iff {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) {g : G} (hg : T.IsHyperbolic g) :
    IsPrimeCircuit (circuitFromMinSet hfree hg (hg.axisEquiv 0).2) ↔
      IsPrimitiveHyperbolic T g := by
  let X := gTreeQuotient T
  let π := gTreeQuotientHom T
  let γ := circuitFromMinSet hfree hg (hg.axisEquiv 0).2
  let x₀ := (hg.axisEquiv 0).1
  have hx₀ : x₀ ∈ T.minSet g := (hg.axisEquiv 0).2
  constructor
  · intro hprime
    refine ⟨hg, fun h k hk heq ↦ ?_⟩
    subst heq
    by_contra hk_ne1
    have hh_hyp : T.IsHyperbolic h :=
      ((T.isHyperbolic_zpow_iff h (k : ℤ)).mp (by simpa using hg)).2
    have hmin_eq : T.minSet (h ^ k) = T.minSet h := by
      rw [← zpow_natCast h k]
      exact hh_hyp.minSet_zpow (n := (k : ℤ)) (by omega)
    have hx₀_h : x₀ ∈ T.minSet h := hmin_eq ▸ hx₀
    let σ := circuitFromMinSet hfree hh_hyp hx₀_h
    have hdr : k * T.translationLength h = T.translationLength (h ^ k) :=
      (T.translationLength_pow h k).symm
    have hpow_eq : circuitCast hdr (circuitPow σ k hk) = γ := by
      apply Circuit.ext_darts
      rw [circuitDarts_circuitCast_eq, circuitDarts_circuitPow]
      simp only [γ, σ, circuitDarts_circuitFromMinSet]
      have hseg_pow : ∀ m : ℕ, 1 ≤ m →
          (Path.darts T.toSerreGraph (T.isTree.reducedPath x₀ ((h ^ m) • x₀))).map π.mapE =
            List.flatten (List.replicate m
              ((Path.darts T.toSerreGraph (T.isTree.reducedPath x₀ (h • x₀))).map π.mapE)) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => rw [pow_one]; simp
        | succ m hm ihm =>
          have hdist_step : T.dist x₀ ((h ^ m) • x₀) +
              T.dist ((h ^ m) • x₀) ((h ^ (m + 1)) • x₀) =
              T.dist x₀ ((h ^ (m + 1)) • x₀) := by
            have hmin_m : T.minSet (h ^ m) = T.minSet h := by
              rw [← zpow_natCast h m]
              exact hh_hyp.minSet_zpow (n := (m : ℤ)) (by omega)
            have hx_m : x₀ ∈ T.minSet (h ^ m) := hmin_m ▸ hx₀_h
            have hmin_m1 : T.minSet (h ^ (m + 1)) = T.minSet h := by
              rw [← zpow_natCast h (m + 1)]
              exact hh_hyp.minSet_zpow (n := ((m + 1 : ℕ) : ℤ)) (by omega)
            have hx_m1 : x₀ ∈ T.minSet (h ^ (m + 1)) := hmin_m1 ▸ hx₀_h
            rw [T.mem_minSet_iff.mp hx_m, T.mem_minSet_iff.mp hx_m1,
              show (h ^ (m + 1)) • x₀ = (h ^ m) • (h • x₀) by rw [pow_succ, mul_smul],
              T.dist_smul, T.mem_minSet_iff.mp hx₀_h,
              T.translationLength_pow, T.translationLength_pow]
            ring
          have hcomp := reducedPath_comp_of_dist_add T.isTree hdist_step
          have hdart_step : Path.darts T.toSerreGraph
                (T.isTree.reducedPath ((h ^ m) • x₀) ((h ^ (m + 1)) • x₀)) =
              (Path.darts T.toSerreGraph (T.isTree.reducedPath x₀ (h • x₀))).map (h ^ m • ·) := by
            rw [show (h ^ (m + 1)) • x₀ = (h ^ m) • (h • x₀) by rw [pow_succ, mul_smul]]
            exact T.darts_reducedPath_smul (h ^ m) x₀ (h • x₀)
          rw [← hcomp, Path.darts_comp, List.map_append, ihm, hdart_step, List.map_map,
            List.replicate_succ', List.flatten_append, List.flatten_singleton]
          congr 1
          exact List.map_congr_left fun e _ ↦ quotientHom_mapE_smul T (h ^ m) e
      exact (hseg_pow k hk).symm
    exact hk_ne1 (hprime (T.translationLength h) σ k hk hdr hpow_eq)
  · rintro ⟨_, hprim⟩ d γ₀ k hk hdr hpow
    have hpow_darts : List.flatten (List.replicate k (circuitDarts γ₀)) = circuitDarts γ := by
      have h1 := congrArg circuitDarts hpow
      rwa [circuitDarts_circuitCast_eq, circuitDarts_circuitPow] at h1
    let E := Path.darts T.toSerreGraph (T.isTree.reducedPath x₀ (g • x₀))
    have hE_len : 1 ≤ E.length := by
      rw [Path.length_darts, T.isTree.length_reducedPath_eq_dist, T.mem_minSet_iff.mp hx₀]
      exact T.translationLength_pos_iff.mpr hg
    have hE_ne : E ≠ [] := List.ne_nil_of_length_pos hE_len
    have hγ₀_ne : circuitDarts γ₀ ≠ [] :=
      List.ne_nil_of_length_pos (by rw [length_circuitDarts]; exact γ₀.length_pos)
    have hD_ne : circuitDarts γ ≠ [] :=
      List.ne_nil_of_length_pos (by rw [length_circuitDarts]; exact γ.length_pos)
    have hbase_eq : γ₀.base = π.mapV x₀ := by
      have hhd_opt : (circuitDarts γ₀).head? = (circuitDarts γ).head? := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
        rw [← hpow_darts, List.replicate_succ, List.flatten_cons,
          List.head?_append_of_ne_nil _ hγ₀_ne]
      have hhead_eq : (circuitDarts γ₀).head hγ₀_ne = (circuitDarts γ).head hD_ne :=
        Option.some.inj ((List.head?_eq_some_head hγ₀_ne).symm.trans
          (hhd_opt.trans (List.head?_eq_some_head hD_ne)))
      have hhead_γ : (circuitDarts γ).head hD_ne = π.mapE (E.head hE_ne) := by
        have hopt : (circuitDarts γ).head? = some (π.mapE (E.head hE_ne)) := by
          rw [circuitDarts_circuitFromMinSet]
          change (E.map π.mapE).head? = some (π.mapE (E.head hE_ne))
          rw [List.head?_map, List.head?_eq_some_head hE_ne]; rfl
        exact Option.some.inj ((List.head?_eq_some_head hD_ne).symm.trans hopt)
      rw [← Path.src_eq_of_mem_head?_darts X γ₀.walk.path (List.head_mem_head? hγ₀_ne),
        hhead_eq, hhead_γ, π.map_src,
        Path.src_eq_of_mem_head?_darts T.toSerreGraph _ (List.head_mem_head? hE_ne)]
    let q₀ : X.Path (π.mapV x₀) (π.mapV x₀) := γ₀.walk.path.cast hbase_eq hbase_eq
    obtain ⟨x₁, p₀, hx₁, hdarts₀, _⟩ := existsUnique_lift_path hfree x₀ q₀
    have hdarts₀' : (Path.darts T.toSerreGraph p₀).map π.mapE = circuitDarts γ₀ := by
      rwa [Path.darts_cast] at hdarts₀
    obtain ⟨h, hh_pt⟩ := (quotientHom_mapV_eq_iff T).mp hx₁.symm
    let E₀ := Path.darts T.toSerreGraph p₀
    have hE₀_ne : E₀ ≠ [] := by
      intro h0
      have := congrArg List.length hdarts₀'
      simp [E₀, h0, length_circuitDarts] at this
      have := γ₀.length_pos
      omega
    have hE₀_ch : E₀.IsChain (fun a b ↦ T.tgt a = T.src b) := isWalkChain_darts p₀
    have hE₀_src : T.src (E₀.head hE₀_ne) = x₀ :=
      Path.src_eq_of_mem_head?_darts T.toSerreGraph p₀ (List.head_mem_head? hE₀_ne)
    have hE₀_tgt : T.tgt (E₀.getLast hE₀_ne) = h • x₀ :=
      (Path.tgt_eq_of_mem_getLast?_darts T.toSerreGraph p₀
        (List.getLast_mem_getLast? hE₀_ne)).trans hh_pt.symm
    obtain ⟨hne_k, hch_k, hsrc_k, htgt_k⟩ :=
      isWalkChain_flatMap_smul T h hE₀_ne hE₀_ch hE₀_src hE₀_tgt k hk
    let Ek := (List.range k).flatMap fun i ↦ E₀.map (h ^ i • ·)
    have hflat_map : ∀ m : ℕ,
        ((List.range m).flatMap fun i ↦ E₀.map (h ^ i • ·)).map π.mapE =
          List.flatten (List.replicate m (E₀.map π.mapE)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append, ihm,
          List.map_map, List.replicate_succ', List.flatten_append, List.flatten_singleton]
        congr 1
        exact List.map_congr_left fun e _ ↦ quotientHom_mapE_smul T (h ^ m) e
    have hmap_Ek : Ek.map π.mapE = E.map π.mapE := by
      calc Ek.map π.mapE
          = List.flatten (List.replicate k (E₀.map π.mapE)) := hflat_map k
        _ = List.flatten (List.replicate k (circuitDarts γ₀)) := by rw [hdarts₀']
        _ = circuitDarts γ := hpow_darts
        _ = E.map π.mapE := circuitDarts_circuitFromMinSet hfree hg hx₀
    have hEk_eq_E : Ek = E := by
      refine eq_of_mapE_eq_from_start hfree (x := x₀) (fun a ha ↦ ?_) (fun a ha ↦ ?_) hch_k
        (isWalkChain_darts (T.isTree.reducedPath x₀ (g • x₀))) hmap_Ek
      · rw [List.head?_eq_some_head hne_k, Option.mem_def, Option.some.injEq] at ha
        subst ha; exact hsrc_k
      · exact Path.src_eq_of_mem_head?_darts T.toSerreGraph _ ha
    have hlast_Ek : Ek.getLast hne_k = E.getLast hE_ne :=
      Option.some.inj ((List.getLast?_eq_some_getLast hne_k).symm.trans
        ((congrArg List.getLast? hEk_eq_E).trans (List.getLast?_eq_some_getLast hE_ne)))
    have hpow_pt : (h ^ k) • x₀ = g • x₀ := by
      calc (h ^ k) • x₀ = T.tgt (Ek.getLast hne_k) := htgt_k.symm
        _ = T.tgt (E.getLast hE_ne) := congrArg T.tgt hlast_Ek
        _ = g • x₀ := Path.tgt_eq_of_mem_getLast?_darts T.toSerreGraph _
              (List.getLast_mem_getLast? hE_ne)
    have hhk_eq : h ^ k = g := by
      have hfix : (g⁻¹ * h ^ k) • x₀ = x₀ := by rw [mul_smul, hpow_pt, inv_smul_smul]
      have h1 := hfree (g⁻¹ * h ^ k) x₀ hfix
      calc h ^ k = g * (g⁻¹ * h ^ k) := by group
        _ = g * 1 := by rw [h1]
        _ = g := mul_one g
    exact hprim h k hk hhk_eq

private lemma isPrimitiveHyperbolic_of_circuitLift {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) (γ : PrimeCircuit (gTreeQuotient T))
    (L : CircuitLift T γ.circuit) : IsPrimitiveHyperbolic T L.elem := by
  obtain ⟨m, hm⟩ := circuitFromMinSet_rotate_of_mem_minSet hfree L.hyp L.memMin
  have hcast : circuitCast L.transLen
      (rotateCircuit (circuitFromMinSet hfree L.hyp (L.hyp.axisEquiv 0).2) m) = γ.circuit := by
    apply Circuit.ext_darts
    rw [circuitDarts_circuitCast_eq, circuitDarts_rotateCircuit, hm,
      circuitDarts_circuitFromMinSet, L.dartsEq]
  have hprime_rot : IsPrimeCircuit
      (rotateCircuit (circuitFromMinSet hfree L.hyp (L.hyp.axisEquiv 0).2) m) := by
    rw [← isPrimeCircuit_circuitCast_iff L.transLen, hcast]
    exact γ.isPrime
  rw [isPrimeCircuit_rotateCircuit_iff] at hprime_rot
  exact (isPrimeCircuit_circuitFromMinSet_iff hfree L.hyp).mp hprime_rot

end BijectionProofs

section Equiv

/-- Canonical bijection between conjugacy classes of primitive hyperbolic elements in $G$ and
cyclic equivalence classes of prime circuits in $X = G \backslash T$ under a free vertex action
(`main.tex:763`). -/
noncomputable def primeHyperbolicClassEquivPrimeCircuitClass {G : Type*} [Group G]
    {T : GTree G} (hfree : IsFreeVertexAction T) :
    PrimeHyperbolicClass G T ≃ PrimeCircuitClass (gTreeQuotient T) where
  toFun := Quotient.lift
    (fun ρ : PrimeHyperbolic G T ↦
      Quotient.mk (circuitSetoid (gTreeQuotient T))
        ⟨T.translationLength ρ.1, circuitFromMinSet hfree ρ.2.1 (ρ.2.1.axisEquiv 0).2,
          (isPrimeCircuit_circuitFromMinSet_iff hfree ρ.2.1).mpr ρ.2⟩)
    (fun ρ₁ ρ₂ (h : IsConj ρ₁.1 ρ₂.1) ↦
      Quotient.sound (circuitFromMinSet_equiv_of_conj hfree ρ₁.2.1 ρ₂.2.1 h))
  invFun := Quotient.lift
    (fun γ : PrimeCircuit (gTreeQuotient T) ↦
      let L := chooseCircuitLift hfree γ.circuit
      Quotient.mk (hyperbolicConjSetoid G T)
        ⟨L.elem, isPrimitiveHyperbolic_of_circuitLift hfree γ L⟩)
    (fun γ₁ γ₂ (heqv : CircuitEquiv (gTreeQuotient T) γ₁ γ₂) ↦ by
      dsimp only
      apply Quotient.sound
      obtain ⟨m, hm⟩ := heqv
      let L₁ := chooseCircuitLift hfree γ₁.circuit
      let L₂ := chooseCircuitLift hfree γ₂.circuit
      let k₁ : ℤ := L₁.hyp.axisEquiv.symm ⟨L₁.base, L₁.memMin⟩
      have hk₁ : (L₁.hyp.axisEquiv k₁).1 = L₁.base :=
        congrArg Subtype.val (L₁.hyp.axisEquiv.apply_symm_apply ⟨L₁.base, L₁.memMin⟩)
      have hrot_darts : (Path.darts T.toSerreGraph (T.isTree.reducedPath
            (L₁.hyp.axisEquiv (k₁ + (m : ℤ))).1
            (L₁.elem • (L₁.hyp.axisEquiv (k₁ + (m : ℤ))).1))).map (gTreeQuotientHom T).mapE =
          (Path.darts T.toSerreGraph (T.isTree.reducedPath L₂.base (L₂.elem • L₂.base))).map
            (gTreeQuotientHom T).mapE := by
        rw [mapE_axis_rotate_add L₁.hyp k₁ m, hk₁, L₁.dartsEq, hm, L₂.dartsEq]
      exact hyperbolic_conj_of_same_projected_darts hfree L₁.hyp L₂.hyp (L₁.hyp.axisEquiv _).2
        L₂.memMin hrot_darts)
  left_inv := by
    intro ρ
    induction ρ using Quotient.inductionOn with
    | h ρ =>
      dsimp only
      apply Quotient.sound
      let γ : PrimeCircuit (gTreeQuotient T) :=
        ⟨T.translationLength ρ.1, circuitFromMinSet hfree ρ.2.1 (ρ.2.1.axisEquiv 0).2,
          (isPrimeCircuit_circuitFromMinSet_iff hfree ρ.2.1).mpr ρ.2⟩
      let L := chooseCircuitLift hfree γ.circuit
      have hdarts : (Path.darts T.toSerreGraph (T.isTree.reducedPath L.base
            (L.elem • L.base))).map (gTreeQuotientHom T).mapE =
          (Path.darts T.toSerreGraph (T.isTree.reducedPath (ρ.2.1.axisEquiv 0).1
            (ρ.1 • (ρ.2.1.axisEquiv 0).1))).map (gTreeQuotientHom T).mapE := by
        rw [L.dartsEq]
        exact circuitDarts_circuitFromMinSet hfree ρ.2.1 (ρ.2.1.axisEquiv 0).2
      exact hyperbolic_conj_of_same_projected_darts hfree L.hyp ρ.2.1 L.memMin
        (ρ.2.1.axisEquiv 0).2 hdarts
  right_inv := by
    intro c
    induction c using Quotient.inductionOn with
    | h γ =>
      dsimp only
      apply Quotient.sound
      let L := chooseCircuitLift hfree γ.circuit
      obtain ⟨m, hm⟩ := circuitFromMinSet_rotate_of_mem_minSet hfree L.hyp L.memMin
      refine ⟨m, ?_⟩
      simpa only [circuitDarts_circuitFromMinSet, L.dartsEq] using hm

/-- Length preservation $v(\rho) = \ell(\gamma)$ under
`primeHyperbolicClassEquivPrimeCircuitClass` (`main.tex:763`). -/
@[simp] theorem classLength_primeHyperbolicClassEquivPrimeCircuitClass {G : Type*} [Group G]
    {T : GTree G} (hfree : IsFreeVertexAction T) (ρ : PrimeHyperbolicClass G T) :
    classLength (primeHyperbolicClassEquivPrimeCircuitClass hfree ρ) =
      hyperbolicClassLength ρ :=
  Quotient.inductionOn ρ fun _ ↦ rfl

end Equiv

end Papers.arxiv_2406_17505
