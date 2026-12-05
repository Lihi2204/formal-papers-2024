module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ján Mináč, Tung T. Nguyen, Nguyễn Duy Tân,
   "On the gcd-graphs over polynomial rings", arXiv:2409.01929,
   https://arxiv.org/abs/2409.01929, DOI: https://doi.org/10.4153/s0008414x25101673. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2409_01929.Defs

import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Primeness of gcd-Graphs over Polynomial Rings

This module formalizes the primeness theory for gcd-graphs `gcdGraph f D` over `K[X]`,
under standard Lean axioms:

* Multiplication by a unit in `(PolyQuot f)ˣ` induces an automorphism of `gcdGraph f D`.
* In any finite connected and anti-connected circulant graph that is not prime, there exists
  a maximal proper module containing `0`, which is a nontrivial proper additive subgroup
  preserved by every graph automorphism fixing `0`.
* When `gcdGraph f {1}` is connected, a connected and anti-connected `gcdGraph f D` fails to be
  prime if and only if some nontrivial proper ideal of `PolyQuot f` is a module.
* An elementary gcd lifting lemma (`exists_polyGcd_sub_mul_eq`) and the exact criterion for an
  ideal `(g)` to be a module (`ideal_isModule_iff`), together with the resulting lexicographic
  (wreath) product decomposition (`wreathProdIso`).
* A counterexample for the trivial ideal `g = 1` to the literal antichain characterization, the
  sharp characterization requiring `g ≠ 1`, the squarefree rigidity corollary (`f = g`), and
  primeness for squarefree `f` with an antichain divisor set `D`.
-/

public section

namespace Papers.arxiv_2409_01929

open Polynomial

section UnitAutomorphism

variable {K : Type*} [Field K]

/-- Multiplication by a unit `a : (PolyQuot f)ˣ` induces a graph automorphism of `gcdGraph f D`. -/
noncomputable def mulUnitIso (f : K[X]) (D : Set K[X]) (a : (PolyQuot f)ˣ) :
    gcdGraph f D ≃g gcdGraph f D where
  toEquiv :=
    { toFun := fun u ↦ (a : PolyQuot f) * u
      invFun := fun u ↦ (a⁻¹ : (PolyQuot f)ˣ) * u
      left_inv := fun u ↦ by simp [← mul_assoc]
      right_inv := fun u ↦ by simp [← mul_assoc] }
  map_rel_iff' := by
    intro u v
    change (gcdGraph f D).Adj ((a : PolyQuot f) * u) ((a : PolyQuot f) * v) ↔
      (gcdGraph f D).Adj u v
    rw [gcdGraph_adj, gcdGraph_adj, ← mul_sub, polyGcdMod_mul_unit]
    have hne : (a : PolyQuot f) * u ≠ (a : PolyQuot f) * v ↔ u ≠ v := by
      rw [not_iff_not]
      refine ⟨fun h ↦ ?_, fun h ↦ congrArg _ h⟩
      have h' := congrArg (fun x : PolyQuot f ↦ (a⁻¹ : (PolyQuot f)ˣ) * x) h
      simpa [← mul_assoc] using h'
    rw [hne]

@[simp]
lemma mulUnitIso_apply (f : K[X]) (D : Set K[X]) (a : (PolyQuot f)ˣ) (u : PolyQuot f) :
    mulUnitIso f D a u = (a : PolyQuot f) * u := by
  unfold mulUnitIso
  rfl

end UnitAutomorphism

section CirculantMaximalModule

/-- Translation by `c` is a graph automorphism of any circulant graph on an `AddCommGroup`. -/
private def circulantTranslateIso {R : Type*} [AddCommGroup R] (S : Set R) (c : R) :
    SimpleGraph.circulantGraph S ≃g SimpleGraph.circulantGraph S where
  toEquiv := Equiv.addLeft c
  map_rel_iff' := by
    intro u v
    change (c + u ≠ c + v ∧ ((c + u) - (c + v) ∈ S ∨ (c + v) - (c + u) ∈ S)) ↔
      (u ≠ v ∧ (u - v ∈ S ∨ v - u ∈ S))
    have h1 : (c + u) - (c + v) = u - v := by abel
    have h2 : (c + v) - (c + u) = v - u := by abel
    simp [h1, h2]

/-- No two proper modules of a connected and anti-connected graph can cover the vertex set. -/
private lemma module_union_ne_univ {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hanti : Gᶜ.Connected) {M₁ M₂ : Set V}
    (hM₁ : G.IsModule M₁) (hM₂ : G.IsModule M₂) (h₁ : M₁ ≠ Set.univ) (h₂ : M₂ ≠ Set.univ) :
    M₁ ∪ M₂ ≠ Set.univ := by
  intro hcov
  have hex_b : ∃ b, b ∉ M₁ := by
    by_contra h
    push Not at h
    exact h₁ (Set.eq_univ_iff_forall.mpr h)
  have hex_a : ∃ a, a ∉ M₂ := by
    by_contra h
    push Not at h
    exact h₂ (Set.eq_univ_iff_forall.mpr h)
  obtain ⟨b, hb₁⟩ := hex_b
  obtain ⟨a, ha₂⟩ := hex_a
  have hb₂ : b ∈ M₂ := by
    have : b ∈ M₁ ∪ M₂ := hcov ▸ Set.mem_univ b
    exact this.resolve_left hb₁
  have ha₁ : a ∈ M₁ := by
    have : a ∈ M₁ ∪ M₂ := hcov ▸ Set.mem_univ a
    exact this.resolve_right ha₂
  have hiff : ∀ x ∈ M₁ \ M₂, ∀ y ∈ M₂, G.Adj x y ↔ G.Adj a b := by
    intro x hx y hy
    have hxy : G.Adj x y ↔ G.Adj x b := hM₂.adj_iff hx.2 hy hb₂
    have hxb : G.Adj x b ↔ G.Adj a b := hM₁.adj_iff_left hb₁ hx.1 ha₁
    exact hxy.trans hxb
  by_cases hab : G.Adj a b
  · have hstep : ∀ {u v : V}, Gᶜ.Adj u v → u ∈ M₁ \ M₂ → v ∈ M₁ \ M₂ := by
      intro u v huv hu
      have hv₂ : v ∉ M₂ := by
        intro hv₂
        exact huv.2 ((hiff u hu v hv₂).mpr hab)
      have hv₁ : v ∈ M₁ := by
        have : v ∈ M₁ ∪ M₂ := hcov ▸ Set.mem_univ v
        exact this.resolve_right hv₂
      exact ⟨hv₁, hv₂⟩
    obtain ⟨w⟩ := hanti.preconnected a b
    have hstay : ∀ {u v : V} (_ : Gᶜ.Walk u v), u ∈ M₁ \ M₂ → v ∈ M₁ \ M₂ := by
      intro u v w
      induction w with
      | nil => exact id
      | cons huv _ ih => intro hu; exact ih (hstep huv hu)
    exact (hstay w ⟨ha₁, ha₂⟩).2 hb₂
  · have hstep : ∀ {u v : V}, G.Adj u v → u ∈ M₁ \ M₂ → v ∈ M₁ \ M₂ := by
      intro u v huv hu
      have hv₂ : v ∉ M₂ := by
        intro hv₂
        exact hab ((hiff u hu v hv₂).mp huv)
      have hv₁ : v ∈ M₁ := by
        have : v ∈ M₁ ∪ M₂ := hcov ▸ Set.mem_univ v
        exact this.resolve_right hv₂
      exact ⟨hv₁, hv₂⟩
    obtain ⟨w⟩ := hconn.preconnected a b
    have hstay : ∀ {u v : V} (_ : G.Walk u v), u ∈ M₁ \ M₂ → v ∈ M₁ \ M₂ := by
      intro u v w
      induction w with
      | nil => exact id
      | cons huv _ ih => intro hu; exact ih (hstep huv hu)
    exact (hstay w ⟨ha₁, ha₂⟩).2 hb₂

/-- In a finite connected and anti-connected circulant graph that is not prime, there exists a
nontrivial proper additive subgroup `H` which is a maximal proper module and is preserved by
every graph automorphism fixing `0`. -/
theorem exists_maximal_module_addSubgroup {R : Type*} [AddCommGroup R] [Finite R] {S : Set R}
    (hconn : (SimpleGraph.circulantGraph S).Connected)
    (hanti : (SimpleGraph.circulantGraph S)ᶜ.Connected)
    (hnot : ¬ (SimpleGraph.circulantGraph S).IsPrimeGraph) :
    ∃ H : AddSubgroup R, H ≠ ⊥ ∧ H ≠ ⊤ ∧
      (SimpleGraph.circulantGraph S).IsModule (H : Set R) ∧
      (∀ φ : SimpleGraph.circulantGraph S ≃g SimpleGraph.circulantGraph S,
        φ 0 = 0 → ∀ x ∈ H, φ x ∈ H) := by
  classical
  let G := SimpleGraph.circulantGraph S
  obtain ⟨M₀, hM₀mod, hM₀ne, hM₀nt⟩ := SimpleGraph.not_isPrimeGraph_iff.mp hnot
  obtain ⟨x₀, hx₀⟩ := hM₀nt.nonempty
  let τ := circulantTranslateIso S (-x₀)
  let M₁ : Set R := τ '' M₀
  have hM₁mod : G.IsModule M₁ := (SimpleGraph.Iso.isModule_image_iff τ).mpr hM₀mod
  have hM₁ne : M₁ ≠ Set.univ := by
    intro h
    apply hM₀ne
    ext y
    simp only [Set.mem_univ, iff_true]
    have hy : τ y ∈ M₁ := h ▸ Set.mem_univ (τ y)
    obtain ⟨z, hz, hzy⟩ := hy
    exact τ.injective hzy ▸ hz
  have hM₁zero : (0 : R) ∈ M₁ := ⟨x₀, hx₀, by change -x₀ + x₀ = 0; abel⟩
  have hM₁nt : M₁.Nontrivial := hM₀nt.image τ.injective
  let P : ℕ → Prop := fun k ↦
    ∃ M : Set R, G.IsModule M ∧ M ≠ Set.univ ∧ M₁ ⊆ M ∧ M.ncard = k
  have hbound : ∀ M : Set R, M.ncard ≤ Nat.card R := by
    intro M
    rw [← Set.ncard_univ (α := R)]
    exact Set.ncard_le_ncard (Set.subset_univ M) (Set.toFinite Set.univ)
  have hP_M₁ : P M₁.ncard := ⟨M₁, hM₁mod, hM₁ne, subset_rfl, rfl⟩
  let kMax : ℕ := Nat.findGreatest P (Nat.card R)
  have hkMax_spec : P kMax :=
    Nat.findGreatest_spec (m := M₁.ncard) (hbound M₁) hP_M₁
  obtain ⟨Hset, hHmod, hHne, hM₁sub, hHcard⟩ := hkMax_spec
  have hHmax : ∀ M : Set R, G.IsModule M → M ≠ Set.univ → Hset ⊆ M → M ⊆ Hset := by
    intro M hMmod hMne hHM
    have hPM : P M.ncard := ⟨M, hMmod, hMne, hM₁sub.trans hHM, rfl⟩
    have hle : M.ncard ≤ Hset.ncard := by
      rw [hHcard]
      exact Nat.le_findGreatest (hbound M) hPM
    have heq : Hset = M := Set.eq_of_subset_of_ncard_le hHM hle (Set.toFinite M)
    exact heq.symm.subset
  have hzero : (0 : R) ∈ Hset := hM₁sub hM₁zero
  have himage_sub : ∀ (φ : G ≃g G), (Hset ∩ (φ '' Hset)).Nonempty → φ '' Hset ⊆ Hset := by
    intro φ hinter
    have hφmod : G.IsModule (φ '' Hset) := (SimpleGraph.Iso.isModule_image_iff φ).mpr hHmod
    have hφne : φ '' Hset ≠ Set.univ := by
      intro h
      apply hHne
      ext y
      simp only [Set.mem_univ, iff_true]
      obtain ⟨z, hz, hzy⟩ := h ▸ Set.mem_univ (φ y)
      exact φ.injective hzy ▸ hz
    have hunion_mod : G.IsModule (Hset ∪ φ '' Hset) :=
      hHmod.union_of_nonempty_inter hφmod hinter
    have hunion_ne : Hset ∪ φ '' Hset ≠ Set.univ :=
      module_union_ne_univ hconn hanti hHmod hφmod hHne hφne
    have hsub := hHmax (Hset ∪ φ '' Hset) hunion_mod hunion_ne Set.subset_union_left
    exact Set.subset_union_right.trans hsub
  have hadd : ∀ {x y : R}, x ∈ Hset → y ∈ Hset → x + y ∈ Hset := by
    intro x y hx hy
    let τx := circulantTranslateIso S x
    have hinter : (Hset ∩ (τx '' Hset)).Nonempty :=
      ⟨x, hx, ⟨0, hzero, by change x + 0 = x; abel⟩⟩
    exact himage_sub τx hinter ⟨y, hy, rfl⟩
  have hneg : ∀ {x : R}, x ∈ Hset → -x ∈ Hset := by
    intro x hx
    let τx := circulantTranslateIso S (-x)
    have hinter : (Hset ∩ (τx '' Hset)).Nonempty :=
      ⟨0, hzero, ⟨x, hx, by change -x + x = 0; abel⟩⟩
    exact himage_sub τx hinter ⟨0, hzero, by change -x + 0 = -x; abel⟩
  let H : AddSubgroup R :=
    { carrier := Hset
      zero_mem' := hzero
      add_mem' := hadd
      neg_mem' := hneg }
  have hHnt : Hset.Nontrivial := hM₁nt.mono hM₁sub
  have hHbot : H ≠ ⊥ := by
    intro hbot
    obtain ⟨a, ha, b, hb, hab⟩ := hHnt
    have ha0 : a = 0 := AddSubgroup.mem_bot.mp (hbot ▸ ha)
    have hb0 : b = 0 := AddSubgroup.mem_bot.mp (hbot ▸ hb)
    exact hab (ha0.trans hb0.symm)
  have hHtop : H ≠ ⊤ := by
    intro htop
    apply hHne
    ext x
    simp only [Set.mem_univ, iff_true]
    change x ∈ H
    rw [htop]
    trivial
  refine ⟨H, hHbot, hHtop, hHmod, ?_⟩
  intro φ hφ0 x hx
  have hinter : (Hset ∩ (φ '' Hset)).Nonempty := ⟨0, hzero, ⟨0, hzero, hφ0⟩⟩
  exact himage_sub φ hinter ⟨x, hx, rfl⟩

end CirculantMaximalModule

section PrimeImpliesIdeal

variable {K : Type*} [Field K]

/-- When `gcdGraph f {1}` is connected, a connected and anti-connected gcd-graph `gcdGraph f D`
fails to be prime if and only if there exists a nontrivial proper ideal `I` of `PolyQuot f`
which is a module in `gcdGraph f D`. -/
theorem not_isPrimeGraph_iff_exists_ideal_isModule [Finite K] {f : K[X]} {D : Set K[X]}
    (hf : f.Monic) (hconn : (gcdGraph f D).Connected) (hanti : (gcdGraph f D)ᶜ.Connected)
    (hunit : (gcdGraph f {1}).Connected) :
    ¬ (gcdGraph f D).IsPrimeGraph ↔
      ∃ I : Ideal (PolyQuot f), I ≠ ⊥ ∧ I ≠ ⊤ ∧ (gcdGraph f D).IsModule (I : Set (PolyQuot f)) := by
  constructor
  · intro hnot
    have _ : Finite (PolyQuot f) := polyQuot_finite hf.ne_zero
    rw [gcdGraph_def] at hconn hanti hnot
    obtain ⟨H, hHbot, hHtop, hHmod, hHinv⟩ :=
      exists_maximal_module_addSubgroup hconn hanti hnot
    rw [← gcdGraph_def] at hHmod
    have hunit_mul : ∀ (u : (PolyQuot f)ˣ) (x : PolyQuot f), x ∈ H → (u : PolyQuot f) * x ∈ H := by
      intro u x hx
      let φ : SimpleGraph.circulantGraph (gcdGenSet f D) ≃g
          SimpleGraph.circulantGraph (gcdGenSet f D) :=
        { toEquiv := (mulUnitIso f D u).toEquiv
          map_rel_iff' := by
            intro a b
            have h1 := (mulUnitIso f D u).map_rel_iff (a := a) (b := b)
            have h2 : (SimpleGraph.circulantGraph (gcdGenSet f D)).Adj = (gcdGraph f D).Adj := by
              rw [gcdGraph_def]
            rw [h2]
            exact h1 }
      have hφ_apply : ∀ y, φ y = (u : PolyQuot f) * y := fun y ↦ mulUnitIso_apply f D u y
      have hφ0 : φ 0 = 0 := by rw [hφ_apply, mul_zero]
      have hmem := hHinv φ hφ0 x hx
      rwa [hφ_apply] at hmem
    have hgen : AddSubgroup.closure (gcdGenSet f {1}) = ⊤ := by
      rw [gcdGraph_def] at hunit
      exact (circulantGraph_connected_iff (fun _ hx ↦ neg_mem_gcdGenSet_iff.mpr hx)).mp hunit
    have hsmul : ∀ (r : PolyQuot f) {x : PolyQuot f}, x ∈ H → r * x ∈ H := by
      intro r
      have hr : r ∈ AddSubgroup.closure (gcdGenSet f {1}) := by rw [hgen]; trivial
      induction hr using AddSubgroup.closure_induction with
      | mem s hs =>
        intro x hx
        have hs1 : polyGcdMod f s = 1 := Set.mem_singleton_iff.mp (mem_gcdGenSet.mp hs)
        obtain ⟨u, rfl⟩ := (polyGcdMod_eq_one_iff_isUnit hf.ne_zero s).mp hs1
        exact hunit_mul u x hx
      | zero =>
        intro x _
        simp
      | add a b _ _ iha ihb =>
        intro x hx
        rw [add_mul]
        exact H.add_mem (iha hx) (ihb hx)
      | neg a _ iha =>
        intro x hx
        have hneg_eq : (-a) * x = -(a * x) := neg_mul a x
        rw [hneg_eq]
        exact H.neg_mem (iha hx)
    let I : Ideal (PolyQuot f) :=
      { carrier := (H : Set (PolyQuot f))
        add_mem' := H.add_mem'
        zero_mem' := H.zero_mem'
        smul_mem' := fun r _ hx ↦ hsmul r hx }
    refine ⟨I, ?_, ?_, hHmod⟩
    · intro hbot
      apply hHbot
      ext x
      change x ∈ I ↔ x = 0
      rw [hbot, Submodule.mem_bot]
    · intro htop
      apply hHtop
      ext x
      change x ∈ I ↔ True
      rw [htop]
      simp
  · rintro ⟨I, hIbot, hItop, hImod⟩
    rw [SimpleGraph.not_isPrimeGraph_iff]
    refine ⟨(I : Set (PolyQuot f)), hImod, ?_, ?_⟩
    · intro huniv
      apply hItop
      ext x
      simp only [Submodule.mem_top, iff_true]
      change x ∈ (I : Set (PolyQuot f))
      rw [huniv]
      trivial
    · have hex : ∃ x ∈ I, x ≠ 0 := by
        by_contra h
        push Not at h
        apply hIbot
        ext x
        exact ⟨fun hx ↦ h x hx, fun hx ↦ hx ▸ I.zero_mem⟩
      obtain ⟨x, hxI, hx0⟩ := hex
      exact ⟨x, hxI, 0, I.zero_mem, hx0⟩

end PrimeImpliesIdeal

section ElementaryGcdLemma

variable {K : Type*} [Field K]

/-- Every non-unit polynomial over a field admits an irreducible factor. -/
private lemma exists_irreducible_dvd_of_monic_ne_one {p : K[X]} (hp : p.Monic) (hp1 : p ≠ 1) :
    ∃ q : K[X], Irreducible q ∧ q ∣ p := by
  have hnu : ¬ IsUnit p := fun hu ↦
    hp1 (monic_eq_one_of_dvd_one hp (isUnit_iff_dvd_one.mp hu))
  obtain ⟨q, _, hqirr, hqdvd⟩ := Polynomial.exists_monic_irreducible_factor p hnu
  exact ⟨q, hqirr, hqdvd⟩

/-- For coprime polynomials `a₁, b` and nonzero `q`, there exists `t₂` such that
`polyGcd (a₁ - b * t₂) q = 1`. -/
private lemma exists_polyGcd_sub_mul_eq_one {a₁ b q : K[X]} (hcop : IsCoprime a₁ b)
    (hq : q ≠ 0) : ∃ t₂ : K[X], polyGcd (a₁ - b * t₂) q = 1 := by
  classical
  let P := (UniqueFactorizationMonoid.normalizedFactors q).toFinset
  let P₂ := P.filter (fun r ↦ ¬ r ∣ a₁)
  let t₂ : K[X] := P₂.prod id
  refine ⟨t₂, ?_⟩
  by_contra hne
  have hm : (polyGcd (a₁ - b * t₂) q).Monic := polyGcd_monic_of_ne_zero hq
  obtain ⟨p, hpirr, hpdvd⟩ := exists_irreducible_dvd_of_monic_ne_one hm hne
  have hpa : p ∣ a₁ - b * t₂ := dvd_trans hpdvd (polyGcd_dvd_left _ _)
  have hpq : p ∣ q := dvd_trans hpdvd (polyGcd_dvd_right _ _)
  obtain ⟨p', hp'mem, hass⟩ :=
    UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hq hpirr hpq
  have hp'P : p' ∈ P := Multiset.mem_toFinset.mpr hp'mem
  have hp'irr : Irreducible p' :=
    UniqueFactorizationMonoid.irreducible_of_normalized_factor p' hp'mem
  have hp'norm : normalize p' = p' :=
    UniqueFactorizationMonoid.normalize_normalized_factor p' hp'mem
  have hp'a : p' ∣ a₁ - b * t₂ := dvd_trans hass.symm.dvd hpa
  by_cases hdvd_a₁ : p' ∣ a₁
  · have hp'bt : p' ∣ b * t₂ := by
      have hsub := dvd_sub hdvd_a₁ hp'a
      simpa using hsub
    rcases hp'irr.prime.dvd_mul.mp hp'bt with hp'b | hp't
    · obtain ⟨u, v, huv⟩ := hcop
      have h1 : p' ∣ 1 := by
        rw [← huv]
        exact dvd_add (dvd_mul_of_dvd_right hdvd_a₁ u) (dvd_mul_of_dvd_right hp'b v)
      exact hp'irr.not_isUnit (isUnit_of_dvd_one h1)
    · have hex : ∃ r ∈ P₂, p' ∣ r := by
        have hprime_prod : ∀ s : Finset K[X], p' ∣ s.prod id → ∃ r ∈ s, p' ∣ r := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro h1
            exact (hp'irr.not_isUnit (isUnit_of_dvd_one (by simpa using h1))).elim
          | @insert r s hr ih =>
            intro h
            rw [Finset.prod_insert hr] at h
            rcases hp'irr.prime.dvd_mul.mp h with h1 | h2
            · exact ⟨r, Finset.mem_insert_self r s, h1⟩
            · obtain ⟨r', hr', hd⟩ := ih h2
              exact ⟨r', Finset.mem_insert_of_mem hr', hd⟩
        exact hprime_prod P₂ hp't
      obtain ⟨r, hrP₂, hp'r⟩ := hex
      have hrP : r ∈ P := (Finset.mem_filter.mp hrP₂).1
      have hr_not : ¬ r ∣ a₁ := (Finset.mem_filter.mp hrP₂).2
      have hrmem := Multiset.mem_toFinset.mp hrP
      have hrirr : Irreducible r :=
        UniqueFactorizationMonoid.irreducible_of_normalized_factor r hrmem
      have hrnorm : normalize r = r :=
        UniqueFactorizationMonoid.normalize_normalized_factor r hrmem
      obtain ⟨w, hw⟩ := hp'r
      have hass_pr : Associated p' r := by
        rcases hrirr.isUnit_or_isUnit hw with hu1 | hu2
        · exact (hp'irr.not_isUnit hu1).elim
        · obtain ⟨u, rfl⟩ := hu2
          exact ⟨u, hw.symm⟩
      have heq_pr : p' = r := by
        rw [← hp'norm, ← hrnorm]
        exact normalize_eq_normalize_iff.mpr ⟨hass_pr.dvd, hass_pr.symm.dvd⟩
      exact hr_not (heq_pr ▸ hdvd_a₁)
  · have hp'P₂ : p' ∈ P₂ := Finset.mem_filter.mpr ⟨hp'P, hdvd_a₁⟩
    have hp't : p' ∣ t₂ := Finset.dvd_prod_of_mem id hp'P₂
    have hp'bt : p' ∣ b * t₂ := dvd_mul_of_dvd_right hp't b
    have hsum := dvd_add hp'a hp'bt
    exact hdvd_a₁ (by simpa using hsum)

/-- Given `a, b, c, f, m ∈ K[X]` with `f, c, m` monic, `gcd(a, b) = gcd(b, c) = m`, and `c ∣ f`,
there exists `t ∈ K[X]` such that `gcd(a - b * t, f) = c`. -/
theorem exists_polyGcd_sub_mul_eq {a b c f m : K[X]} (hf : f.Monic) (hc : c.Monic) (hm : m.Monic)
    (hab : polyGcd a b = m) (hbc : polyGcd b c = m) (hcf : c ∣ f) :
    ∃ t : K[X], polyGcd (a - b * t) f = c := by
  by_cases hb0 : b = 0
  · subst hb0
    refine ⟨0, ?_⟩
    simp only [zero_mul, sub_zero]
    have hmc : c = m := by
      rw [← hbc, polyGcd_zero_left hc]
    have hac : polyGcd a 0 = c := hab.trans hmc.symm
    have hca : c ∣ a := by
      rw [← hac]
      exact polyGcd_dvd_left a 0
    have hass : Associated a c := by
      classical
      rw [polyGcd_eq_gcd, gcd_zero_right] at hac
      rw [← hac]
      exact (normalize_associated a).symm
    have h1 : polyGcd a f ∣ c := by
      have : polyGcd a f ∣ a := polyGcd_dvd_left a f
      exact dvd_trans this hass.dvd
    have h2 : c ∣ polyGcd a f := dvd_polyGcd hca hcf
    exact monic_eq_of_associated (polyGcd_monic_of_ne_zero hf.ne_zero) hc
      (associated_of_dvd_dvd h1 h2)
  · have hma : m ∣ a := hab ▸ polyGcd_dvd_left a b
    have hmb : m ∣ b := hab ▸ polyGcd_dvd_right a b
    have hmc : m ∣ c := hbc ▸ polyGcd_dvd_right b c
    have hmf : m ∣ f := dvd_trans hmc hcf
    obtain ⟨a', ha'⟩ := hma
    obtain ⟨b', hb'⟩ := hmb
    obtain ⟨c', hc'⟩ := hmc
    obtain ⟨f', hf'⟩ := hmf
    have hb'0 : b' ≠ 0 := fun h ↦ hb0 (by rw [hb', h, mul_zero])
    have hc'mon : c'.Monic := by
      have hlc : m.leadingCoeff * c'.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hc', hc.leadingCoeff]
      exact Polynomial.Monic.def.mpr (by simpa [hm.leadingCoeff] using hlc)
    have hf'mon : f'.Monic := by
      have hlc : m.leadingCoeff * f'.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hf', hf.leadingCoeff]
      exact Polynomial.Monic.def.mpr (by simpa [hm.leadingCoeff] using hlc)
    have hc'f' : c' ∣ f' := (mul_dvd_mul_iff_left hm.ne_zero).mp (hc' ▸ hf' ▸ hcf)
    have hab' : polyGcd a' b' = 1 := by
      have hmul : m * polyGcd a' b' = m * 1 := by
        rw [← polyGcd_mul_left hm, ← ha', ← hb', hab, mul_one]
      exact mul_left_cancel₀ hm.ne_zero hmul
    have hbc' : polyGcd b' c' = 1 := by
      have hmul : m * polyGcd b' c' = m * 1 := by
        rw [← polyGcd_mul_left hm, ← hb', ← hc', hbc, mul_one]
      exact mul_left_cancel₀ hm.ne_zero hmul
    have hcop_bc : IsCoprime b' c' := (polyGcd_eq_one_iff_isCoprime hc'mon.ne_zero).mp hbc'
    have hcop_ab : IsCoprime a' b' := (polyGcd_eq_one_iff_isCoprime hb'0).mp hab'
    obtain ⟨u, v, huv⟩ := hcop_bc
    let t₁ : K[X] := u * a'
    let a₁ : K[X] := a' * v
    have hstep1 : a' - b' * t₁ = a₁ * c' := by
      dsimp only [t₁, a₁]
      linear_combination -a' * huv
    have hcop_a₁b : IsCoprime a₁ b' := by
      obtain ⟨x, y, hxy⟩ := hcop_ab
      refine ⟨x * c', x * t₁ + y, ?_⟩
      linear_combination hxy - x * hstep1
    obtain ⟨q, hq⟩ := hc'f'
    have hq0 : q ≠ 0 := fun h ↦ hf'mon.ne_zero (by rw [hq, h, mul_zero])
    obtain ⟨t₂, ht₂⟩ := exists_polyGcd_sub_mul_eq_one hcop_a₁b hq0
    refine ⟨t₁ + c' * t₂, ?_⟩
    have heq : a - b * (t₁ + c' * t₂) = m * (c' * (a₁ - b' * t₂)) := by
      rw [ha', hb']
      linear_combination m * hstep1
    rw [heq, hf', hq, polyGcd_mul_left hm, polyGcd_mul_left hc'mon, ht₂, mul_one, ← hc']

end ElementaryGcdLemma

section PrimeCriterion

variable {K : Type*} [Field K]

/-- Membership in `Ideal.span {mkQ f g}` is equivalent to divisibility by `g` when `g ∣ f`. -/
private lemma mkQ_mem_span_iff_dvd {f g p : K[X]} (hgf : g ∣ f) :
    mkQ f p ∈ Ideal.span ({mkQ f g} : Set (PolyQuot f)) ↔ g ∣ p := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨q, rfl⟩ := mkQ_surjective f u
    rw [← map_mul, mkQ_eq_iff] at hu
    have hgp : g ∣ p - g * q := dvd_trans hgf hu
    have hsum := dvd_add hgp (dvd_mul_right g q)
    simpa using hsum
  · rintro ⟨q, rfl⟩
    exact ⟨mkQ f q, map_mul (mkQ f) g q⟩

/-- Criterion for a principal ideal `(g)` of `PolyQuot f` to be a module in `gcdGraph f D`. -/
theorem ideal_isModule_iff {f g : K[X]} (hf : f.Monic) (hg : g.Monic) (hgf : g ∣ f)
    {D : Set K[X]} (hD : ∀ d ∈ D, d ∈ properMonicDivisors f) :
    (gcdGraph f D).IsModule (Ideal.span ({mkQ f g} : Set (PolyQuot f)) : Set (PolyQuot f)) ↔
      {h ∈ monicDivisors f | polyGcd h g ∈ projDivisors g {d ∈ D | ¬ g ∣ d}} =
        {d ∈ D | ¬ g ∣ d} := by
  let D₁ : Set K[X] := {d ∈ D | ¬ g ∣ d}
  let D₁bar : Set K[X] := projDivisors g D₁
  let I : Ideal (PolyQuot f) := Ideal.span ({mkQ f g} : Set (PolyQuot f))
  have hfD : f ∉ D := fun hfmem ↦ (mem_properMonicDivisors.mp (hD f hfmem)).2.2 rfl
  constructor
  · intro hmod
    ext h
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hh, hbar⟩
      obtain ⟨hhmon, hhf⟩ := mem_monicDivisors.mp hh
      obtain ⟨d, hd₁, hd_eq⟩ := mem_projDivisors.mp hbar
      obtain ⟨hdD, hgd⟩ := hd₁
      obtain ⟨hdmon, hdf, _⟩ := mem_properMonicDivisors.mp (hD d hdD)
      have hmmon : (polyGcd d g).Monic := polyGcd_monic_of_ne_zero hg.ne_zero
      have hhg : polyGcd h g = polyGcd d g := hd_eq.symm
      have hgd_eq : polyGcd g d = polyGcd d g := polyGcd_comm g d
      obtain ⟨t, ht⟩ := exists_polyGcd_sub_mul_eq hf hdmon hmmon hhg hgd_eq hdf
      have hnotI : mkQ f h ∉ (I : Set (PolyQuot f)) := by
        intro hmem
        have hgh : g ∣ h := (mkQ_mem_span_iff_dvd hgf).mp hmem
        have h1 : polyGcd h g = g := by
          rw [polyGcd_comm]
          exact polyGcd_eq_self_of_dvd hg hgh
        rw [h1] at hhg
        exact hgd (hhg.symm ▸ polyGcd_dvd_left d g)
      have hgtI : mkQ f (g * t) ∈ (I : Set (PolyQuot f)) :=
        (mkQ_mem_span_iff_dvd hgf).mpr (dvd_mul_right g t)
      have hadj1 : (gcdGraph f D).Adj (mkQ f h) (mkQ f (g * t)) := by
        rw [gcdGraph_adj_of_proper hf hfD, ← map_sub, polyGcdMod_mkQ, ht]
        exact hdD
      have hadj0 : (gcdGraph f D).Adj (mkQ f h) 0 :=
        (hmod.adj_iff hnotI hgtI I.zero_mem).mp hadj1
      rw [gcdGraph_adj_of_proper hf hfD, sub_zero, polyGcdMod_mkQ,
        polyGcd_eq_self_of_dvd hhmon hhf] at hadj0
      exact ⟨hadj0, fun hgh ↦ hnotI ((mkQ_mem_span_iff_dvd hgf).mpr hgh)⟩
    · rintro ⟨hdD, hgd⟩
      obtain ⟨hdmon, hdf, _⟩ := mem_properMonicDivisors.mp (hD h hdD)
      exact ⟨mem_monicDivisors.mpr ⟨hdmon, hdf⟩, mem_projDivisors.mpr ⟨h, ⟨hdD, hgd⟩, rfl⟩⟩
  · intro hcrit
    rw [SimpleGraph.isModule_iff]
    intro x hx u v hu hv
    have haux : ∀ {u' v' : PolyQuot f}, u' ∈ (I : Set (PolyQuot f)) →
        v' ∈ (I : Set (PolyQuot f)) → (gcdGraph f D).Adj x u' → (gcdGraph f D).Adj x v' := by
      intro u' v' hu' hv' hadj
      obtain ⟨a, rfl⟩ := mkQ_surjective f x
      obtain ⟨p₁, rfl⟩ := mkQ_surjective f u'
      obtain ⟨p₂, rfl⟩ := mkQ_surjective f v'
      obtain ⟨t₁, ht₁⟩ := (mkQ_mem_span_iff_dvd hgf).mp hu'
      obtain ⟨t₂, ht₂⟩ := (mkQ_mem_span_iff_dvd hgf).mp hv'
      subst ht₁; subst ht₂
      rw [gcdGraph_adj_of_proper hf hfD, ← map_sub, polyGcdMod_mkQ] at hadj ⊢
      have hga : ¬ g ∣ a := fun h ↦ hx ((mkQ_mem_span_iff_dvd hgf).mpr h)
      have hnot_g : ¬ g ∣ polyGcd (a - g * t₁) f := by
        intro hg1
        have hsub : g ∣ a - g * t₁ := dvd_trans hg1 (polyGcd_dvd_left _ _)
        have hsum := dvd_add hsub (dvd_mul_right g t₁)
        exact hga (by simpa using hsum)
      have hmem1 : polyGcd (a - g * t₁) f ∈ D₁ := ⟨hadj, hnot_g⟩
      have hag_bar : polyGcd a g ∈ D₁bar := by
        refine mem_projDivisors.mpr ⟨polyGcd (a - g * t₁) f, hmem1, ?_⟩
        rw [polyGcd_polyGcd_of_dvd hgf]
        have h1 : a - g * t₁ = a + (-t₁) * g := by ring
        rw [h1, polyGcd_add_mul_right]
      have h2bar : polyGcd (polyGcd (a - g * t₂) f) g ∈ D₁bar := by
        rw [polyGcd_polyGcd_of_dvd hgf]
        have h2 : a - g * t₂ = a + (-t₂) * g := by ring
        rw [h2, polyGcd_add_mul_right]
        exact hag_bar
      have h2mon : polyGcd (a - g * t₂) f ∈ monicDivisors f :=
        mem_monicDivisors.mpr ⟨polyGcd_monic_of_ne_zero hf.ne_zero, polyGcd_dvd_right _ _⟩
      have h2mem : polyGcd (a - g * t₂) f ∈
          {h ∈ monicDivisors f | polyGcd h g ∈ D₁bar} := ⟨h2mon, h2bar⟩
      rw [hcrit] at h2mem
      exact h2mem.1
    exact ⟨haux hu hv, haux hv hu⟩

/-- Helper: `(p %ₘ g) %ₘ g = p %ₘ g` for monic `g`. -/
private lemma modByMonic_idem {g : K[X]} (hg : g.Monic) (p : K[X]) :
    (p %ₘ g) %ₘ g = p %ₘ g := by
  by_cases hg1 : g.degree = 0
  · have hg_eq : g = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero hg (Polynomial.natDegree_eq_of_degree_eq_some hg1)
    subst hg_eq
    simp
  · exact (Polynomial.modByMonic_eq_self_iff hg).mpr (Polynomial.degree_modByMonic_lt p hg)

/-- Helper: `(p + g * s) %ₘ g = p %ₘ g` for monic `g`. -/
private lemma modByMonic_add_mul_left {g : K[X]} (hg : g.Monic) (p s : K[X]) :
    (p + g * s) %ₘ g = p %ₘ g := by
  have hgs : (g * s) %ₘ g = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hg).mpr (dvd_mul_right g s)
  rw [Polynomial.add_modByMonic, hgs, add_zero]

/-- Helper: `(p + g * s) /ₘ g = p /ₘ g + s` for monic `g`. -/
private lemma divByMonic_add_mul_left {g : K[X]} (hg : g.Monic) (p s : K[X]) :
    (p + g * s) /ₘ g = p /ₘ g + s := by
  have h1 := Polynomial.modByMonic_add_div (p + g * s) g
  have h2 := Polynomial.modByMonic_add_div p g
  rw [modByMonic_add_mul_left hg] at h1
  have h3 : g * ((p + g * s) /ₘ g) = g * (p /ₘ g + s) := by
    linear_combination h1 - h2
  exact mul_left_cancel₀ hg.ne_zero h3

/-- Helper: `(p %ₘ g) /ₘ g = 0` for monic `g`. -/
private lemma divByMonic_modByMonic_self {g : K[X]} (hg : g.Monic) (p : K[X]) :
    (p %ₘ g) /ₘ g = 0 := by
  have h1 := Polynomial.modByMonic_add_div (p %ₘ g) g
  rw [modByMonic_idem hg] at h1
  have h2 : g * ((p %ₘ g) /ₘ g) = g * 0 := by linear_combination h1
  exact mul_left_cancel₀ hg.ne_zero h2

/-- When the principal ideal `(g)` is a module in `gcdGraph f D`, `gcdGraph f D` decomposes
as the lexicographic (wreath) product of `gcdGraph g D₁bar` and `gcdGraph (f / g) D₂tilde`. -/
noncomputable def wreathProdIso {f g : K[X]} (hf : f.Monic) (hg : g.Monic) (hgf : g ∣ f)
    {D : Set K[X]} (hD : ∀ d ∈ D, d ∈ properMonicDivisors f)
    (hmod : (gcdGraph f D).IsModule
      (Ideal.span ({mkQ f g} : Set (PolyQuot f)) : Set (PolyQuot f))) :
    gcdGraph f D ≃g
      (gcdGraph g (projDivisors g {d ∈ D | ¬ g ∣ d})).lexProd
        (gcdGraph (f / g) (idealDivisors g {d ∈ D | g ∣ d})) := by
  have hfg : g * (f / g) = f := by
    obtain ⟨q, hq⟩ := hgf
    rw [hq, mul_div_cancel_left₀ q hg.ne_zero]
  have hqmon : (f / g).Monic := by
    have hlc : g.leadingCoeff * (f / g).leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, hfg, hf.leadingCoeff]
    exact Polynomial.Monic.def.mpr (by simpa [hg.leadingCoeff] using hlc)
  have hcrit := (ideal_isModule_iff hf hg hgf hD).mp hmod
  let toFun : PolyQuot f → PolyQuot g × PolyQuot (f / g) := fun u ↦
    Quotient.liftOn u (fun p ↦ (mkQ g p, mkQ (f / g) (p /ₘ g))) (fun p q hpq ↦ by
      have hsub : f ∣ p - q := by
        have hmem : p - q ∈ Ideal.span ({f} : Set K[X]) := by
          simpa [Submodule.quotientRel_def] using hpq
        exact Ideal.mem_span_singleton.mp hmem
      obtain ⟨r, hr⟩ := hsub
      have hp : p = q + g * ((f / g) * r) := by
        linear_combination hr - r * hfg
      apply Prod.ext
      · rw [mkQ_eq_iff]
        exact dvd_trans hgf ⟨r, hr⟩
      · rw [hp, divByMonic_add_mul_left hg, mkQ_eq_iff]
        exact ⟨r, by ring⟩)
  let repMod : PolyQuot g → K[X] := fun u ↦
    Quotient.liftOn u (fun p ↦ p %ₘ g) (fun p q hpq ↦ by
      have hsub : g ∣ p - q := by
        have hmem : p - q ∈ Ideal.span ({g} : Set K[X]) := by
          simpa [Submodule.quotientRel_def] using hpq
        exact Ideal.mem_span_singleton.mp hmem
      obtain ⟨r, hr⟩ := hsub
      have hp : p = q + g * r := by linear_combination hr
      rw [hp, modByMonic_add_mul_left hg])
  let liftMul : PolyQuot (f / g) → PolyQuot f := fun v ↦
    Quotient.liftOn v (fun m ↦ mkQ f (g * m)) (fun m₁ m₂ hm ↦ by
      have hsub : (f / g) ∣ m₁ - m₂ := by
        have hmem : m₁ - m₂ ∈ Ideal.span ({f / g} : Set K[X]) := by
          simpa [Submodule.quotientRel_def] using hm
        exact Ideal.mem_span_singleton.mp hmem
      rw [mkQ_eq_iff, ← mul_sub, ← hfg]
      exact mul_dvd_mul_left g hsub)
  have htoFun_mk : ∀ p : K[X], toFun (mkQ f p) = (mkQ g p, mkQ (f / g) (p /ₘ g)) := fun p ↦ by
    rw [mkQ_def]; rfl
  have hrepMod_mk : ∀ p : K[X], repMod (mkQ g p) = p %ₘ g := fun p ↦ by
    rw [mkQ_def]; rfl
  have hliftMul_mk : ∀ m : K[X], liftMul (mkQ (f / g) m) = mkQ f (g * m) := fun m ↦ by
    rw [mkQ_def]; rfl
  let invFun : PolyQuot g × PolyQuot (f / g) → PolyQuot f := fun z ↦
    mkQ f (repMod z.1) + liftMul z.2
  have hleft : Function.LeftInverse invFun toFun := by
    intro u
    obtain ⟨p, rfl⟩ := mkQ_surjective f u
    dsimp only [invFun]
    rw [htoFun_mk, hrepMod_mk, hliftMul_mk, ← map_add, Polynomial.modByMonic_add_div p g]
  have hright : Function.RightInverse invFun toFun := by
    rintro ⟨u, v⟩
    obtain ⟨a, rfl⟩ := mkQ_surjective g u
    obtain ⟨b, rfl⟩ := mkQ_surjective (f / g) v
    dsimp only [invFun]
    rw [hrepMod_mk, hliftMul_mk, ← map_add, htoFun_mk]
    apply Prod.ext
    · rw [mkQ_eq_iff]
      have hrem : a %ₘ g + g * b - a = g * (b - a /ₘ g) := by
        linear_combination Polynomial.modByMonic_add_div a g
      exact ⟨b - a /ₘ g, hrem⟩
    · rw [divByMonic_add_mul_left hg, divByMonic_modByMonic_self hg, zero_add]
  refine { toEquiv := ⟨toFun, invFun, hleft, hright⟩, map_rel_iff' := ?_ }
  intro u v
  obtain ⟨p, rfl⟩ := mkQ_surjective f u
  obtain ⟨q, rfl⟩ := mkQ_surjective f v
  change ((gcdGraph g (projDivisors g {d ∈ D | ¬ g ∣ d})).lexProd
      (gcdGraph (f / g) (idealDivisors g {d ∈ D | g ∣ d}))).Adj
      (toFun (mkQ f p)) (toFun (mkQ f q)) ↔
    (gcdGraph f D).Adj (mkQ f p) (mkQ f q)
  rw [htoFun_mk, htoFun_mk, SimpleGraph.lexProd_adj, gcdGraph_adj, gcdGraph_adj, gcdGraph_adj]
  rw [← map_sub, ← map_sub, ← map_sub, polyGcdMod_mkQ, polyGcdMod_mkQ, polyGcdMod_mkQ]
  by_cases hgpq : mkQ g p = mkQ g q
  · simp only [hgpq, ne_eq, not_true_eq_false, false_and, true_and, false_or]
    have hdvd_g : g ∣ p - q := mkQ_eq_iff.mp hgpq
    obtain ⟨r, hr⟩ := hdvd_g
    have hpmq_rem : p %ₘ g = q %ₘ g := by
      have hp : p = q + g * r := by linear_combination hr
      rw [hp, modByMonic_add_mul_left hg]
    have hdiv_sub : p - q = g * (p /ₘ g - q /ₘ g) := by
      linear_combination (Polynomial.modByMonic_add_div p g).symm -
        (Polynomial.modByMonic_add_div q g).symm + hpmq_rem
    have hne : ¬ mkQ (f / g) (p /ₘ g) = mkQ (f / g) (q /ₘ g) ↔ ¬ mkQ f p = mkQ f q := by
      rw [not_iff_not, mkQ_eq_iff, mkQ_eq_iff, hdiv_sub]
      conv_rhs => rw [← hfg]
      rw [mul_dvd_mul_iff_left hg.ne_zero]
    have hgcd : polyGcd (p - q) f = g * polyGcd (p /ₘ g - q /ₘ g) (f / g) := by
      rw [hdiv_sub]
      conv_lhs => rw [← hfg]
      rw [polyGcd_mul_left hg]
    rw [hne, hgcd, mem_idealDivisors]
    have hm1 : (polyGcd (p /ₘ g - q /ₘ g) (f / g)).Monic :=
      polyGcd_monic_of_ne_zero hqmon.ne_zero
    simp only [hm1, true_and, Set.mem_ofPred_eq, dvd_mul_right, and_true]
  · simp only [hgpq, ne_eq, not_false_eq_true, true_and, false_and, or_false]
    have hnot_g : ¬ g ∣ p - q := fun h ↦ hgpq (mkQ_eq_iff.mpr h)
    have hne_f : mkQ f p ≠ mkQ f q := fun h ↦ hnot_g (dvd_trans hgf (mkQ_eq_iff.mp h))
    simp only [hne_f]
    have hnot_gcd : ¬ g ∣ polyGcd (p - q) f :=
      fun h ↦ hnot_g (dvd_trans h (polyGcd_dvd_left _ _))
    have hmem_mon : polyGcd (p - q) f ∈ monicDivisors f :=
      mem_monicDivisors.mpr ⟨polyGcd_monic_of_ne_zero hf.ne_zero, polyGcd_dvd_right _ _⟩
    have hstep : polyGcd (p - q) g ∈ projDivisors g {d ∈ D | ¬ g ∣ d} ↔
        polyGcd (p - q) f ∈ {d ∈ D | ¬ g ∣ d} := by
      rw [← polyGcd_polyGcd_of_dvd hgf (p - q)]
      have heq := congrArg (fun S ↦ polyGcd (p - q) f ∈ S) hcrit
      simp only [Set.mem_ofPred_eq, hmem_mon, true_and] at heq
      exact eq_iff_iff.mp heq
    rw [hstep]
    simp [hnot_gcd]

/-- Existence form of the wreath-product decomposition when `(g)` is a module in `gcdGraph f D`. -/
theorem wreathProdIso_of_ideal_isModule {f g : K[X]} (hf : f.Monic) (hg : g.Monic) (hgf : g ∣ f)
    {D : Set K[X]} (hD : ∀ d ∈ D, d ∈ properMonicDivisors f)
    (hmod : (gcdGraph f D).IsModule
      (Ideal.span ({mkQ f g} : Set (PolyQuot f)) : Set (PolyQuot f))) :
    Nonempty (gcdGraph f D ≃g
      (gcdGraph g (projDivisors g {d ∈ D | ¬ g ∣ d})).lexProd
        (gcdGraph (f / g) (idealDivisors g {d ∈ D | g ∣ d}))) :=
  ⟨wreathProdIso hf hg hgf hD hmod⟩

end PrimeCriterion

section AntichainAndCounterexample

variable {K : Type*} [Field K]

/-- Two nonzero polynomials have equal radicals iff they share the same irreducible factors. -/
private lemma polyRad_eq_iff {a b : K[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    polyRad a = polyRad b ↔ ∀ p : K[X], Irreducible p → (p ∣ a ↔ p ∣ b) := by
  classical
  constructor
  · intro heq p hp
    rw [← irreducible_dvd_polyRad_iff ha hp, heq, irreducible_dvd_polyRad_iff hb hp]
  · intro hiff
    rw [polyRad_def, polyRad_def]
    congr 1
    ext p
    simp only [Multiset.mem_toFinset]
    constructor
    · intro hp
      have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
      have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor p hp
      have hpa : p ∣ a := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp
      have hpb : p ∣ b := (hiff p hirr).mp hpa
      obtain ⟨q, hq, hass⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hb hirr hpb
      have hqnorm := UniqueFactorizationMonoid.normalize_normalized_factor q hq
      have hpq : p = q := by
        rw [← hnorm, ← hqnorm]
        exact normalize_eq_normalize_iff.mpr ⟨hass.dvd, hass.symm.dvd⟩
      exact hpq ▸ hq
    · intro hp
      have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
      have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor p hp
      have hpb : p ∣ b := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp
      have hpa : p ∣ a := (hiff p hirr).mpr hpb
      obtain ⟨q, hq, hass⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd ha hirr hpa
      have hqnorm := UniqueFactorizationMonoid.normalize_normalized_factor q hq
      have hpq : p = q := by
        rw [← hnorm, ← hqnorm]
        exact normalize_eq_normalize_iff.mpr ⟨hass.dvd, hass.symm.dvd⟩
      exact hpq ▸ hq

/-- Counterexample showing that for the trivial ideal `g = 1`, the antichain characterization
fails: over `ZMod 3` with `f = X * (X + 1)`, `D = {X, X + 1}`, and `g = 1`, `gcdGraph f D` is
connected and anti-connected, `D` is an antichain with `gcdFinset D = 1`, and the ideal `(1)`
is a module, yet `¬ (∀ d ∈ D, d ∣ 1)` and `f ≠ 1`. -/
theorem prop_sufficient_condition_prime_counterexample :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let f : (ZMod 3)[X] := X * (X + 1)
    let D : Finset (ZMod 3)[X] := {X, X + 1}
    let g : (ZMod 3)[X] := 1
    f.Monic ∧ Squarefree f ∧ g.Monic ∧ g ∣ f ∧
      (∀ d ∈ D, d ∈ properMonicDivisors f) ∧
      (∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ → ¬ d₁ ∣ d₂) ∧
      gcdFinset D = 1 ∧
      (gcdGraph f (D : Set (ZMod 3)[X])).Connected ∧
      (gcdGraph f (D : Set (ZMod 3)[X]))ᶜ.Connected ∧
      (gcdGraph f (D : Set (ZMod 3)[X])).IsModule
        (Ideal.span ({mkQ f g} : Set (PolyQuot f)) : Set (PolyQuot f)) ∧
      ¬ (∀ d ∈ D, d ∣ g) ∧ f ≠ g := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  dsimp only
  let f : (ZMod 3)[X] := X * (X + 1)
  let D : Finset (ZMod 3)[X] := {X, X + 1}
  let g : (ZMod 3)[X] := 1
  have hXmon : (X : (ZMod 3)[X]).Monic := Polynomial.monic_X
  have hX1mon : (X + 1 : (ZMod 3)[X]).Monic := Polynomial.monic_X_add_C 1
  have hfmon : f.Monic := hXmon.mul hX1mon
  have hcop : IsCoprime (X : (ZMod 3)[X]) (X + 1) := ⟨-1, 1, by ring⟩
  have hXirr : Irreducible (X : (ZMod 3)[X]) := Polynomial.irreducible_X
  have hX1irr : Irreducible (X + 1 : (ZMod 3)[X]) :=
    Polynomial.irreducible_of_degree_eq_one (by compute_degree!)
  have hsq : Squarefree f :=
    squarefree_mul_iff.mpr ⟨hcop.isRelPrime, hXirr.squarefree, hX1irr.squarefree⟩
  have hX1deg : (X + 1 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
  have hdf : f.natDegree = 2 := by
    dsimp only [f]
    rw [Polynomial.natDegree_mul hXmon.ne_zero hX1mon.ne_zero, Polynomial.natDegree_X, hX1deg]
  have hXne : (X : (ZMod 3)[X]) ≠ f := by
    intro h
    have hd := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_X, hdf] at hd
    omega
  have hX1ne : (X + 1 : (ZMod 3)[X]) ≠ f := by
    intro h
    have hd := congrArg Polynomial.natDegree h
    rw [hX1deg, hdf] at hd
    omega
  have hDprop : ∀ d ∈ D, d ∈ properMonicDivisors f := by
    intro d hd
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact mem_properMonicDivisors.mpr ⟨hXmon, dvd_mul_right _ _, hXne⟩
    · exact mem_properMonicDivisors.mpr ⟨hX1mon, dvd_mul_left _ _, hX1ne⟩
  have hanti_d : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ → ¬ d₁ ∣ d₂ := by
    intro d₁ hd₁ d₂ hd₂ hne hdvd
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd₁ hd₂
    rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
    · exact hne rfl
    · have h1 : (X : (ZMod 3)[X]) ∣ 1 := by
        simpa using dvd_sub hdvd (dvd_refl (X : (ZMod 3)[X]))
      exact hXirr.not_isUnit (isUnit_of_dvd_one h1)
    · have h1 : (X + 1 : (ZMod 3)[X]) ∣ 1 := by
        simpa using dvd_sub (dvd_refl (X + 1 : (ZMod 3)[X])) hdvd
      exact hX1irr.not_isUnit (isUnit_of_dvd_one h1)
    · exact hne rfl
  have hgcdD : gcdFinset D = 1 := by
    have hd1 : gcdFinset D ∣ X := gcdFinset_dvd (by simp [D])
    have hd2 : gcdFinset D ∣ X + 1 := gcdFinset_dvd (by simp [D])
    have h1 : gcdFinset D ∣ 1 := by
      obtain ⟨a, b, hab⟩ := hcop
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hd1 a) (dvd_mul_of_dvd_right hd2 b)
    have hne0 : gcdFinset D ≠ 0 := fun h ↦ one_ne_zero (zero_dvd_iff.mp (h ▸ h1))
    have hnorm : normalize (gcdFinset D) = gcdFinset D := by
      rw [gcdFinset_def]
      exact Finset.normalize_gcd
    have hmon : (gcdFinset D).Monic := hnorm ▸ Polynomial.monic_normalize hne0
    exact monic_eq_one_of_dvd_one hmon h1
  have hspan_all : ∀ H : AddSubgroup (PolyQuot f), mkQ f 1 ∈ H → mkQ f X ∈ H → H = ⊤ := by
    intro H h1 hX
    rw [eq_top_iff]
    intro u _
    obtain ⟨p, rfl⟩ := mkQ_surjective f u
    have hrem_deg : (p %ₘ f).natDegree < 2 := by
      have hlt := Polynomial.degree_modByMonic_lt p hfmon
      by_cases hp0 : p %ₘ f = 0
      · simp [hp0]
      · rw [Polynomial.degree_eq_natDegree hp0, Polynomial.degree_eq_natDegree hfmon.ne_zero,
          hdf] at hlt
        exact WithBot.coe_lt_coe.mp hlt
    have hpq : mkQ f p = mkQ f (p %ₘ f) := by
      rw [mkQ_eq_iff]
      have hdiv := Polynomial.modByMonic_add_div p f
      exact ⟨p /ₘ f, by linear_combination hdiv.symm⟩
    rw [hpq]
    have hlin : p %ₘ f = C ((p %ₘ f).coeff 0) + C ((p %ₘ f).coeff 1) * X := by
      ext n
      match n with
      | 0 => simp
      | 1 => simp
      | n + 2 =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
          Nat.succ_ne_zero, ↓reduceIte]
        have hgt : (p %ₘ f).natDegree < n + 2 := by omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt
    rw [hlin, map_add, map_mul]
    have hCmem : ∀ c : ZMod 3, ∀ z ∈ H, mkQ f (C c) * z ∈ H := by
      intro c z hz
      have hc : (c : ZMod 3) = (c.val : ZMod 3) := (ZMod.natCast_zmod_val c).symm
      rw [hc, map_natCast, map_natCast, ← nsmul_eq_mul]
      exact H.nsmul_mem hz c.val
    refine H.add_mem ?_ (hCmem _ _ hX)
    have h1' : mkQ f (C ((p %ₘ f).coeff 0)) = mkQ f (C ((p %ₘ f).coeff 0)) * mkQ f 1 := by
      simp
    rw [h1']
    exact hCmem _ _ h1
  have hconn : (gcdGraph f (D : Set (ZMod 3)[X])).Connected := by
    rw [gcdGraph_def, circulantGraph_connected_iff (fun _ hx ↦ neg_mem_gcdGenSet_iff.mpr hx)]
    have hXmem : mkQ f X ∈ AddSubgroup.closure (gcdGenSet f (D : Set (ZMod 3)[X])) := by
      refine AddSubgroup.subset_closure ?_
      rw [mem_gcdGenSet, polyGcdMod_mkQ, polyGcd_eq_self_of_dvd hXmon (dvd_mul_right _ _)]
      simp [D]
    have hX1mem : mkQ f (X + 1) ∈ AddSubgroup.closure (gcdGenSet f (D : Set (ZMod 3)[X])) := by
      refine AddSubgroup.subset_closure ?_
      rw [mem_gcdGenSet, polyGcdMod_mkQ, polyGcd_eq_self_of_dvd hX1mon (dvd_mul_left _ _)]
      simp [D]
    have h1mem : mkQ f 1 ∈ AddSubgroup.closure (gcdGenSet f (D : Set (ZMod 3)[X])) := by
      have hsub := AddSubgroup.sub_mem _ hX1mem hXmem
      simpa [← map_sub] using hsub
    exact hspan_all _ h1mem hXmem
  have hanti : (gcdGraph f (D : Set (ZMod 3)[X]))ᶜ.Connected := by
    rw [gcdGraph_compl hfmon, gcdGraph_def,
      circulantGraph_connected_iff (fun _ hx ↦ neg_mem_gcdGenSet_iff.mpr hx)]
    have h1notD : (1 : (ZMod 3)[X]) ∉ (D : Set (ZMod 3)[X]) := by
      simp only [D, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hd := congrArg Polynomial.natDegree h; simp at hd
      · have hd := congrArg Polynomial.natDegree h
        rw [Polynomial.natDegree_one, hX1deg] at hd; omega
    have h1nef : (1 : (ZMod 3)[X]) ≠ f := by
      intro h
      have hd := congrArg Polynomial.natDegree h
      rw [Polynomial.natDegree_one, hdf] at hd; omega
    have h1mem : mkQ f 1 ∈
        AddSubgroup.closure (gcdGenSet f (properMonicDivisors f \ (D : Set (ZMod 3)[X]))) := by
      refine AddSubgroup.subset_closure ?_
      rw [mem_gcdGenSet, polyGcdMod_mkQ, polyGcd_one_left]
      exact ⟨mem_properMonicDivisors.mpr ⟨Polynomial.monic_one, one_dvd f, h1nef⟩, h1notD⟩
    have hX2cop : IsCoprime (X + 2 : (ZMod 3)[X]) f := by
      have hc1 : IsCoprime (X + 2 : (ZMod 3)[X]) X := by
        have h4 : (4 : (ZMod 3)[X]) = 1 := by
          have hz : (4 : ZMod 3) = 1 := by decide
          calc (4 : (ZMod 3)[X]) = C (4 : ZMod 3) := (map_ofNat C 4).symm
            _ = C (1 : ZMod 3) := by rw [hz]
            _ = 1 := map_one C
        refine ⟨2, -2, ?_⟩
        calc (2 : (ZMod 3)[X]) * (X + 2) + (-2) * X = 4 := by ring
          _ = 1 := h4
      have hc2 : IsCoprime (X + 2 : (ZMod 3)[X]) (X + 1) := ⟨1, -1, by ring⟩
      exact hc1.mul_right hc2
    have hX2mem : mkQ f (X + 2) ∈
        AddSubgroup.closure (gcdGenSet f (properMonicDivisors f \ (D : Set (ZMod 3)[X]))) := by
      refine AddSubgroup.subset_closure ?_
      rw [mem_gcdGenSet, polyGcdMod_mkQ,
        (polyGcd_eq_one_iff_isCoprime hfmon.ne_zero).mpr hX2cop]
      exact ⟨mem_properMonicDivisors.mpr ⟨Polynomial.monic_one, one_dvd f, h1nef⟩, h1notD⟩
    have hXmem : mkQ f X ∈
        AddSubgroup.closure (gcdGenSet f (properMonicDivisors f \ (D : Set (ZMod 3)[X]))) := by
      have h2mem := AddSubgroup.add_mem _ h1mem h1mem
      have hsub := AddSubgroup.sub_mem _ hX2mem h2mem
      have heq : mkQ f (X + 2) - (mkQ f 1 + mkQ f 1) = mkQ f X := by
        rw [← map_add, ← map_sub]
        congr 1
        ring
      rwa [heq] at hsub
    exact hspan_all _ h1mem hXmem
  have hmod1 : (gcdGraph f (D : Set (ZMod 3)[X])).IsModule
      (Ideal.span ({mkQ f g} : Set (PolyQuot f)) : Set (PolyQuot f)) := by
    have huniv : (Ideal.span ({mkQ f g} : Set (PolyQuot f)) : Set (PolyQuot f)) = Set.univ := by
      ext u
      simp only [SetLike.mem_coe, Set.mem_univ, iff_true]
      dsimp only [g]
      rw [map_one, Ideal.span_singleton_one]
      trivial
    rw [huniv]
    exact SimpleGraph.isModule_univ _
  have hnotdvd : ¬ (∀ d ∈ D, d ∣ g) := by
    intro h
    have hX1 : (X : (ZMod 3)[X]) ∣ 1 := h X (by simp [D])
    exact hXirr.not_isUnit (isUnit_of_dvd_one hX1)
  have hfneg : f ≠ g := by
    intro h
    have hd := congrArg Polynomial.natDegree h
    dsimp only [g] at hd
    rw [hdf, Polynomial.natDegree_one] at hd
    omega
  exact ⟨hfmon, hsq, Polynomial.monic_one, one_dvd f, hDprop, hanti_d, hgcdD, hconn, hanti,
    hmod1, hnotdvd, hfneg⟩

/-- Sharp antichain characterization of when a proper ideal `(g)` (`g ≠ 1`) is a module in
`gcdGraph f D`. -/
theorem ideal_isModule_iff_of_antichain {f g : K[X]} (hf : f.Monic) (hg : g.Monic) (hgf : g ∣ f)
    (hg1 : g ≠ 1) {D : Finset K[X]} (hD : ∀ d ∈ D, d ∈ properMonicDivisors f)
    (hanti_d : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ → ¬ d₁ ∣ d₂) (hgcd : gcdFinset D = 1) :
    (gcdGraph f (D : Set K[X])).IsModule
        (Ideal.span ({mkQ f g} : Set (PolyQuot f)) : Set (PolyQuot f)) ↔
      (∀ d ∈ D, d ∣ g) ∧ (∀ d ∈ D, polyRad (g / d) = polyRad (f / d)) := by
  have hDset : ∀ d ∈ (D : Set K[X]), d ∈ properMonicDivisors f := fun d hd ↦ hD d hd
  rw [ideal_isModule_iff hf hg hgf hDset]
  let D₁ : Set K[X] := {d ∈ (D : Set K[X]) | ¬ g ∣ d}
  let D₁bar : Set K[X] := projDivisors g D₁
  constructor
  · intro hcrit
    have hD₁_dvd : ∀ d ∈ D₁, d ∣ g := by
      intro d hd₁
      have hgd_mon : polyGcd d g ∈ monicDivisors f :=
        mem_monicDivisors.mpr
          ⟨polyGcd_monic_of_ne_zero hg.ne_zero, dvd_trans (polyGcd_dvd_right d g) hgf⟩
      have hgd_bar : polyGcd (polyGcd d g) g ∈ D₁bar := by
        rw [polyGcd_polyGcd_of_dvd dvd_rfl]
        exact mem_projDivisors.mpr ⟨d, hd₁, rfl⟩
      have hgd_mem : polyGcd d g ∈ D₁ := by
        change polyGcd d g ∈ {d ∈ (D : Set K[X]) | ¬ g ∣ d}
        rw [← hcrit]
        exact ⟨hgd_mon, hgd_bar⟩
      by_contra hnot
      have hne : polyGcd d g ≠ d := fun heq ↦ hnot (heq ▸ polyGcd_dvd_right d g)
      exact hanti_d (polyGcd d g) hgd_mem.1 d hd₁.1 hne (polyGcd_dvd_left d g)
    have hD₁_ne : D₁.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hall_g : ∀ d ∈ D, g ∣ d := by
        intro d hd
        by_contra hnot
        have : d ∈ D₁ := ⟨hd, hnot⟩
        rw [hempty] at this
        exact this
      have hg_dvd_1 : g ∣ 1 := hgcd ▸ dvd_gcdFinset hall_g
      exact hg1 (monic_eq_one_of_dvd_one hg hg_dvd_1)
    have hD₁_eq : ∀ d ∈ D, d ∈ D₁ := by
      intro d₂ hd₂
      refine ⟨hd₂, ?_⟩
      intro hgd₂
      obtain ⟨d₁, hd₁⟩ := hD₁_ne
      have hd₁g : d₁ ∣ g := hD₁_dvd d₁ hd₁
      have hne : d₁ ≠ d₂ := fun heq ↦ hd₁.2 (heq ▸ hgd₂)
      exact hanti_d d₁ hd₁.1 d₂ hd₂ hne (dvd_trans hd₁g hgd₂)
    have hdvd_all : ∀ d ∈ D, d ∣ g := fun d hd ↦ hD₁_dvd d (hD₁_eq d hd)
    refine ⟨hdvd_all, ?_⟩
    intro d hd
    have hdmon : d.Monic := (mem_properMonicDivisors.mp (hD d hd)).1
    have hdg : d ∣ g := hdvd_all d hd
    have hdf : d ∣ f := dvd_trans hdg hgf
    have hgd_eq : d * (g / d) = g := by
      obtain ⟨q, hq⟩ := hdg; rw [hq, mul_div_cancel_left₀ q hdmon.ne_zero]
    have hfd_eq : d * (f / d) = f := by
      obtain ⟨q, hq⟩ := hdf; rw [hq, mul_div_cancel_left₀ q hdmon.ne_zero]
    have hgd0 : g / d ≠ 0 := fun h ↦ hg.ne_zero (by rw [← hgd_eq, h, mul_zero])
    have hfd0 : f / d ≠ 0 := fun h ↦ hf.ne_zero (by rw [← hfd_eq, h, mul_zero])
    rw [polyRad_eq_iff hgd0 hfd0]
    intro p hpirr
    constructor
    · intro hpg
      have hdiv : g / d ∣ f / d :=
        (mul_dvd_mul_iff_left hdmon.ne_zero).mp (by rw [hgd_eq, hfd_eq]; exact hgf)
      exact dvd_trans hpg hdiv
    · intro hpf
      by_contra hnot_pg
      classical
      let p' : K[X] := normalize p
      have hp'mon : p'.Monic := Polynomial.monic_normalize hpirr.ne_zero
      have hp'irr : Irreducible p' := (normalize_associated p).symm.irreducible hpirr
      have hp'pf : p' ∣ f / d := dvd_trans (normalize_associated p).dvd hpf
      have hp'notg : ¬ p' ∣ g / d :=
        fun h ↦ hnot_pg (dvd_trans (normalize_associated p).symm.dvd h)
      have hgcd_p' : polyGcd p' (g / d) = 1 := by
        have h1 : polyGcd p' (g / d) ∣ p' := polyGcd_dvd_left _ _
        obtain ⟨w, hw⟩ := h1
        rcases hp'irr.isUnit_or_isUnit hw with hu | huw
        · exact monic_eq_one_of_dvd_one (polyGcd_monic_of_ne_zero hgd0)
            (isUnit_iff_dvd_one.mp hu)
        · obtain ⟨u, rfl⟩ := huw
          have hp'_dvd : p' ∣ polyGcd p' (g / d) := ⟨(u⁻¹ : K[X]ˣ), by
            have hu_inv : (u : K[X]) * (u⁻¹ : K[X]ˣ) = 1 := by exact_mod_cast u.mul_inv
            calc polyGcd p' (g / d) = polyGcd p' (g / d) * ((u : K[X]) * (u⁻¹ : K[X]ˣ)) := by
                  rw [hu_inv, mul_one]
              _ = (polyGcd p' (g / d) * (u : K[X])) * (u⁻¹ : K[X]ˣ) := by ring
              _ = p' * (u⁻¹ : K[X]ˣ) := by rw [← hw]⟩
          exact (hp'notg (dvd_trans hp'_dvd (polyGcd_dvd_right _ _))).elim
      have hhmon : (d * p').Monic := hdmon.mul hp'mon
      have hhf : d * p' ∣ f := by
        rw [← hfd_eq]
        exact mul_dvd_mul_left d hp'pf
      have hhg : polyGcd (d * p') g = d := by
        conv_lhs => rw [← hgd_eq]
        rw [polyGcd_mul_left hdmon, hgcd_p', mul_one]
      have hbar : polyGcd (d * p') g ∈ D₁bar := by
        rw [hhg]
        exact mem_projDivisors.mpr ⟨d, hD₁_eq d hd, polyGcd_eq_self_of_dvd hdmon hdg⟩
      have hmem : d * p' ∈ D₁ := by
        change d * p' ∈ {d ∈ (D : Set K[X]) | ¬ g ∣ d}
        rw [← hcrit]
        exact ⟨mem_monicDivisors.mpr ⟨hhmon, hhf⟩, hbar⟩
      have hne : d ≠ d * p' := by
        intro heq
        have hp'1 : p' = 1 := mul_left_cancel₀ hdmon.ne_zero (by simpa using heq.symm)
        exact hp'irr.not_isUnit (hp'1 ▸ isUnit_one)
      exact hanti_d d hd (d * p') hmem.1 hne (dvd_mul_right d p')
  · rintro ⟨hdvd_all, hrad_all⟩
    have hD₁_eq : ∀ d ∈ D, ¬ g ∣ d := by
      intro d hd hgd
      have hdg : d ∣ g := hdvd_all d hd
      have hdmon : d.Monic := (mem_properMonicDivisors.mp (hD d hd)).1
      have hdeq : d = g := monic_eq_of_associated hdmon hg (associated_of_dvd_dvd hdg hgd)
      have hex_other : ∃ d' ∈ D, d' ≠ d := by
        by_contra h
        push Not at h
        have hsub : ∀ x ∈ D, g ∣ x := fun x hx ↦ by rw [h x hx, hdeq]
        exact hg1 (monic_eq_one_of_dvd_one hg (hgcd ▸ dvd_gcdFinset hsub))
      obtain ⟨d', hd'D, hd'ne⟩ := hex_other
      exact hanti_d d' hd'D d hd hd'ne (hdeq ▸ hdvd_all d' hd'D)
    ext h
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hhmon_f, hbar⟩
      obtain ⟨hhmon, hhf⟩ := mem_monicDivisors.mp hhmon_f
      obtain ⟨d, ⟨hdD, _⟩, hdg_eq⟩ := mem_projDivisors.mp hbar
      have hdmon : d.Monic := (mem_properMonicDivisors.mp (hD d hdD)).1
      have hdg : d ∣ g := hdvd_all d hdD
      have hdf : d ∣ f := dvd_trans hdg hgf
      have hgd_eq : d * (g / d) = g := by
        obtain ⟨q, hq⟩ := hdg; rw [hq, mul_div_cancel_left₀ q hdmon.ne_zero]
      have hfd_eq : d * (f / d) = f := by
        obtain ⟨q, hq⟩ := hdf; rw [hq, mul_div_cancel_left₀ q hdmon.ne_zero]
      have hgd0 : g / d ≠ 0 := fun h ↦ hg.ne_zero (by rw [← hgd_eq, h, mul_zero])
      have hfd0 : f / d ≠ 0 := fun h ↦ hf.ne_zero (by rw [← hfd_eq, h, mul_zero])
      have hhg : polyGcd h g = d := by
        rw [← hdg_eq, polyGcd_eq_self_of_dvd hdmon hdg]
      have hdh : d ∣ h := hhg ▸ polyGcd_dvd_left h g
      obtain ⟨h₁, hh₁⟩ := hdh
      have hh₁mon : h₁.Monic := by
        have hlc : d.leadingCoeff * h₁.leadingCoeff = 1 := by
          rw [← Polynomial.leadingCoeff_mul, ← hh₁, hhmon.leadingCoeff]
        exact Polynomial.Monic.def.mpr (by simpa [hdmon.leadingCoeff] using hlc)
      have hh₁f : h₁ ∣ f / d :=
        (mul_dvd_mul_iff_left hdmon.ne_zero).mp (by rw [hfd_eq, ← hh₁]; exact hhf)
      have hgcd_h₁ : polyGcd h₁ (g / d) = 1 := by
        have hmul : d * polyGcd h₁ (g / d) = d * 1 := by
          rw [← polyGcd_mul_left hdmon, ← hh₁, hgd_eq, hhg, mul_one]
        exact mul_left_cancel₀ hdmon.ne_zero hmul
      have hh₁1 : h₁ = 1 := by
        by_contra hne1
        obtain ⟨p, hpirr, hph₁⟩ := exists_irreducible_dvd_of_monic_ne_one hh₁mon hne1
        have hpf : p ∣ f / d := dvd_trans hph₁ hh₁f
        have hpg : p ∣ g / d := ((polyRad_eq_iff hgd0 hfd0).mp (hrad_all d hdD) p hpirr).mpr hpf
        have hp1 : p ∣ 1 := hgcd_h₁ ▸ dvd_polyGcd hph₁ hpg
        exact hpirr.not_isUnit (isUnit_of_dvd_one hp1)
      have hhd : h = d := by rw [hh₁, hh₁1, mul_one]
      rw [hhd]
      exact ⟨hdD, hD₁_eq d hdD⟩
    · rintro ⟨hdD, hgd⟩
      obtain ⟨hdmon, hdf, _⟩ := mem_properMonicDivisors.mp (hD h hdD)
      exact ⟨mem_monicDivisors.mpr ⟨hdmon, hdf⟩, mem_projDivisors.mpr ⟨h, ⟨hdD, hgd⟩, rfl⟩⟩

/-- When `f` is squarefree and `D` is an antichain with `gcdFinset D = 1`, any monic divisor
`g ∣ f` with `g ≠ 1` whose principal ideal `(g)` is a module in `gcdGraph f D` must equal `f`. -/
theorem eq_of_ideal_isModule_of_squarefree {f g : K[X]} (hf : f.Monic) (hsq : Squarefree f)
    (hg : g.Monic) (hgf : g ∣ f) (hg1 : g ≠ 1) {D : Finset K[X]}
    (hD : ∀ d ∈ D, d ∈ properMonicDivisors f)
    (hanti_d : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ → ¬ d₁ ∣ d₂) (hgcd : gcdFinset D = 1)
    (hmod : (gcdGraph f (D : Set K[X])).IsModule
      (Ideal.span ({mkQ f g} : Set (PolyQuot f)) : Set (PolyQuot f))) :
    f = g := by
  obtain ⟨hdvd_all, hrad_all⟩ :=
    (ideal_isModule_iff_of_antichain hf hg hgf hg1 hD hanti_d hgcd).mp hmod
  have hDne : D.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    classical
    rw [gcdFinset_def, Finset.gcd_empty] at hgcd
    exact zero_ne_one hgcd
  obtain ⟨d, hdD⟩ := hDne
  have hdmon : d.Monic := (mem_properMonicDivisors.mp (hD d hdD)).1
  have hdg : d ∣ g := hdvd_all d hdD
  have hdf : d ∣ f := dvd_trans hdg hgf
  have hgd_eq : d * (g / d) = g := by
    obtain ⟨q, hq⟩ := hdg; rw [hq, mul_div_cancel_left₀ q hdmon.ne_zero]
  have hfd_eq : d * (f / d) = f := by
    obtain ⟨q, hq⟩ := hdf; rw [hq, mul_div_cancel_left₀ q hdmon.ne_zero]
  have hgd_mon : (g / d).Monic := by
    have hlc : d.leadingCoeff * (g / d).leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, hgd_eq, hg.leadingCoeff]
    exact Polynomial.Monic.def.mpr (by simpa [hdmon.leadingCoeff] using hlc)
  have hfd_mon : (f / d).Monic := by
    have hlc : d.leadingCoeff * (f / d).leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, hfd_eq, hf.leadingCoeff]
    exact Polynomial.Monic.def.mpr (by simpa [hdmon.leadingCoeff] using hlc)
  have hgd_sq : Squarefree (g / d) :=
    hsq.squarefree_of_dvd (dvd_trans ⟨d, by rw [mul_comm, hgd_eq]⟩ hgf)
  have hfd_sq : Squarefree (f / d) :=
    hsq.squarefree_of_dvd ⟨d, by rw [mul_comm, hfd_eq]⟩
  have heq_div : g / d = f / d := by
    rw [← polyRad_eq_self_of_squarefree hgd_mon hgd_sq,
      ← polyRad_eq_self_of_squarefree hfd_mon hfd_sq]
    exact hrad_all d hdD
  rw [← hfd_eq, ← heq_div, hgd_eq]

/-- If `gcdGraph f D` is connected and `f ≠ 1` is monic, then `gcdFinset D = 1`. -/
private lemma gcdFinset_eq_one_of_connected {f : K[X]} (hf : f.Monic) (hf1 : f ≠ 1)
    {D : Finset K[X]} (hD : ∀ d ∈ D, d ∈ properMonicDivisors f)
    (hconn : (gcdGraph f (D : Set K[X])).Connected) :
    gcdFinset D = 1 := by
  classical
  have hnt : Nontrivial (PolyQuot f) := by
    rw [Ideal.Quotient.nontrivial_iff, Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
    exact fun h ↦ hf1 (monic_eq_one_of_dvd_one hf h)
  have hDne : D.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    have hwalk_eq : ∀ {u v : PolyQuot f}, (gcdGraph f (∅ : Set K[X])).Walk u v → u = v := by
      intro u v w
      cases w with
      | nil => rfl
      | cons hadj _ =>
        rw [gcdGraph_adj] at hadj
        exact hadj.2.elim
    obtain ⟨w⟩ := hconn.preconnected (0 : PolyQuot f) (1 : PolyQuot f)
    exact zero_ne_one (hwalk_eq (by simpa using w))
  obtain ⟨d₀, hd₀⟩ := hDne
  have hm_dvd_f : gcdFinset D ∣ f :=
    dvd_trans (gcdFinset_dvd hd₀) (mem_properMonicDivisors.mp (hD d₀ hd₀)).2.1
  have hm0 : gcdFinset D ≠ 0 := fun h ↦ hf.ne_zero (zero_dvd_iff.mp (h ▸ hm_dvd_f))
  have hm_mon : (gcdFinset D).Monic := by
    have hnorm : normalize (gcdFinset D) = gcdFinset D := by
      rw [gcdFinset_def]
      exact Finset.normalize_gcd
    exact hnorm ▸ Polynomial.monic_normalize hm0
  have hgen : AddSubgroup.closure (gcdGenSet f (D : Set K[X])) = ⊤ := by
    rw [gcdGraph_def] at hconn
    exact (circulantGraph_connected_iff (fun _ hx ↦ neg_mem_gcdGenSet_iff.mpr hx)).mp hconn
  let I : Ideal (PolyQuot f) := Ideal.span ({mkQ f (gcdFinset D)} : Set (PolyQuot f))
  have hsub : AddSubgroup.closure (gcdGenSet f (D : Set K[X])) ≤ I.toAddSubgroup := by
    rw [AddSubgroup.closure_le]
    intro u hu
    obtain ⟨p, rfl⟩ := mkQ_surjective f u
    rw [mem_gcdGenSet, polyGcdMod_mkQ] at hu
    change mkQ f p ∈ I
    rw [mkQ_mem_span_iff_dvd hm_dvd_f]
    exact dvd_trans (gcdFinset_dvd hu) (polyGcd_dvd_left p f)
  have h1I : mkQ f 1 ∈ I := by
    have : mkQ f 1 ∈ AddSubgroup.closure (gcdGenSet f (D : Set K[X])) := by
      rw [hgen]; trivial
    exact hsub this
  have hm1 : gcdFinset D ∣ 1 := (mkQ_mem_span_iff_dvd hm_dvd_f).mp h1I
  exact monic_eq_one_of_dvd_one hm_mon hm1

/-- Every connected and anti-connected gcd-graph `gcdGraph f D` over a finite field with `f`
squarefree, `gcdGraph f {1}` connected, and `D` an antichain of proper monic divisors is prime. -/
theorem isPrimeGraph_of_squarefree_antichain [Finite K] {f : K[X]} (hf : f.Monic)
    (hsq : Squarefree f) (hunit : (gcdGraph f {1}).Connected) {D : Finset K[X]}
    (hD : ∀ d ∈ D, d ∈ properMonicDivisors f)
    (hanti_d : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ → ¬ d₁ ∣ d₂)
    (hconn : (gcdGraph f (D : Set K[X])).Connected)
    (hanti : (gcdGraph f (D : Set K[X]))ᶜ.Connected) :
    (gcdGraph f (D : Set K[X])).IsPrimeGraph := by
  by_cases hf1 : f = 1
  · subst hf1
    have _ : Subsingleton (PolyQuot (1 : K[X])) := by
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨p, rfl⟩ := mkQ_surjective 1 x
      obtain ⟨q, rfl⟩ := mkQ_surjective 1 y
      exact mkQ_eq_iff.mpr (one_dvd _)
    exact SimpleGraph.isPrimeGraph_of_subsingleton _
  · have hgcd : gcdFinset D = 1 := gcdFinset_eq_one_of_connected hf hf1 hD hconn
    by_contra hnot
    obtain ⟨I, hIbot, hItop, hImod⟩ :=
      (not_isPrimeGraph_iff_exists_ideal_isModule hf hconn hanti hunit).mp hnot
    let J : Ideal K[X] := I.comap (mkQ f)
    have hg₀ := IsPrincipalIdealRing.principal J
    obtain ⟨g₀, hg₀_eq⟩ := hg₀
    have hfJ : f ∈ J := by
      change mkQ f f ∈ I
      rw [mkQ_eq_zero_iff.mpr dvd_rfl]
      exact I.zero_mem
    have hg₀f : g₀ ∣ f := by
      rw [hg₀_eq, Submodule.mem_span_singleton] at hfJ
      obtain ⟨q, hq⟩ := hfJ
      exact ⟨q, by linear_combination hq.symm⟩
    have hg₀0 : g₀ ≠ 0 := fun h ↦ hf.ne_zero (zero_dvd_iff.mp (h ▸ hg₀f))
    classical
    let g : K[X] := normalize g₀
    have hgmon : g.Monic := Polynomial.monic_normalize hg₀0
    have hgf : g ∣ f := dvd_trans (normalize_associated g₀).dvd hg₀f
    have hIeq : I = Ideal.span ({mkQ f g} : Set (PolyQuot f)) := by
      ext u
      obtain ⟨p, rfl⟩ := mkQ_surjective f u
      rw [mkQ_mem_span_iff_dvd hgf]
      change p ∈ J ↔ g ∣ p
      rw [hg₀_eq, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨q, hq⟩
        exact dvd_trans (normalize_associated g₀).dvd ⟨q, by linear_combination hq.symm⟩
      · intro hgp
        obtain ⟨q, hq⟩ := dvd_trans (normalize_associated g₀).symm.dvd hgp
        exact ⟨q, by linear_combination hq.symm⟩
    have hg1 : g ≠ 1 := by
      intro h
      apply hItop
      rw [hIeq, h, map_one, Ideal.span_singleton_one]
    have hgf_ne : g ≠ f := by
      intro h
      apply hIbot
      rw [hIeq, h, mkQ_eq_zero_iff.mpr dvd_rfl, Ideal.span_singleton_zero]
    rw [hIeq] at hImod
    exact hgf_ne
      (eq_of_ideal_isModule_of_squarefree hf hsq hgmon hgf hg1 hD hanti_d hgcd hImod).symm

end AntichainAndCounterexample

end Papers.arxiv_2409_01929
