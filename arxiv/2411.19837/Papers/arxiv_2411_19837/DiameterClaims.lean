module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan Farrell, Chris Parker, "The
   connectivity of the normalising and permuting graph of a finite soluble group",
   arXiv:2411.19837, https://arxiv.org/abs/2411.19837. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.Fitting
public import PaperLib.GroupTheory.Finite.Hall.PiGroup
public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import PaperLib.GroupTheory.Subgroup.ChiefSeries
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Papers.arxiv_2411_19837.Graphs
public import TauCeti.GroupTheory.TrivialIntersection

import PaperLib.GroupTheory.LatticeNormalReflection.Quasihamiltonian
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow
import Papers.arxiv_2411_19837.Aschbacher
import Papers.arxiv_2411_19837.MinimalNormalDistance
import Papers.arxiv_2411_19837.Preliminaries
import Papers.arxiv_2411_19837.Thompson

/-!
# Section 5 Obstruction Claims for the Normalising Graph Diameter Bound

This module formalizes the group-theoretic helper lemmas and Claims (1)–(3.5), (6), and (7) from
Section 5 of Farrell and Parker (2024), used in `DiameterBound.lean` to prove
$\mathrm{diam}(\Gamma(G)) \le 6$ for non-Frobenius finite soluble groups under standard Lean axioms.

## Main declarations

* `exists_isMinimalNormal_le_of_normal`: every non-trivial normal subgroup of a finite group
  contains a minimal normal subgroup.
* `pCore_ne_bot_of_prime_dvd_fitting`: $O_p(G) \ne 1$ whenever $p \mid |F(G)|$.
* `sup_inf_assoc_of_le_subgroup`: modular identity $(F \sqcup H) \sqcap Y = F \sqcup (H \sqcap Y)$
  for normal $F \le Y$.
* `isHallPiSubgroup_in_normal_sup`: a Hall $\pi'$-subgroup of $H$ is a Hall $\pi'$-subgroup of $G$
  when $G = FH$ with $F \trianglelefteq G$ a $\pi$-group.
* `minimalNormal_obstruction_claims`: Claims (1)–(3.5) for any minimal normal subgroup $M$ when
  $\mathrm{edist}_{\Gamma(G)}(x, x^*) > 6$.
* `not_isPGroup_of_mem_normalizer`: Claim (6) showing $x \in N_G(S)$ is not a $t$-element.
* `center_le_centralizer_of_prime_order`: Claim (7) showing $Z(S) \le C_G(y)$.

## Source correspondence

* `Normalising_and_Permuting_Graphs.tex`, Section 5:
  Claims `\label{clm1}`, and
  `\label{clm7}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_19837

open Subgroup
open scoped Pointwise

/-! ### 1. Group-Theoretic and Subgroup Helpers -/

/-- Every non-trivial normal subgroup of a finite group contains a minimal normal subgroup. -/
theorem exists_isMinimalNormal_le_of_normal {G : Type*} [Group G] [Finite G]
    {K : Subgroup G} (hK_norm : K.Normal) (hK_ne : K ≠ ⊥) :
    ∃ M : Subgroup G, PaperLib.Subgroup.IsMinimalNormal M ∧ M ≤ K := by
  classical
  have hex : ∃ d : ℕ, ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊥ ∧ M ≤ K ∧ Nat.card M = d :=
    ⟨Nat.card K, K, hK_norm, hK_ne, le_rfl, rfl⟩
  obtain ⟨M, hM_norm, hM_ne, hMK, hM_card⟩ := Nat.find_spec hex
  refine ⟨M, (PaperLib.Subgroup.isMinimalNormal_def M).mpr
    ⟨hM_norm, hM_ne, fun L hLn hLM ↦ ?_⟩, hMK⟩
  by_cases hL : L = ⊥
  · exact Or.inl hL
  · exact Or.inr (Subgroup.eq_of_le_of_card_ge hLM
      (hM_card ▸ Nat.find_min' hex ⟨L, hLn, hL, hLM.trans hMK, rfl⟩))

/-- If a prime $p$ divides $|F(G)|$ in a finite group $G$, then $O_p(G) \ne \bot$. -/
theorem pCore_ne_bot_of_prime_dvd_fitting {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card (Subgroup.fittingSubgroup G)) :
    Subgroup.pCore p G ≠ ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  let F := Subgroup.fittingSubgroup G
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := F)
  have hP_char : (P : Subgroup F).Characteristic := Sylow.characteristic_of_normal P inferInstance
  let Q : Subgroup G := (P : Subgroup F).map F.subtype
  have hQ_norm : Q.Normal := ⟨fun x hx g ↦ by
    rcases Subgroup.mem_map.mp hx with ⟨a, ha, rfl⟩
    have hmap := Subgroup.characteristic_iff_map_eq.mp hP_char (MulAut.conjNormal (H := F) g)
    have hmem : MulAut.conjNormal (H := F) g a ∈ (P : Subgroup F) := by
      rw [← hmap]; exact Subgroup.mem_map_of_mem (MulAut.conjNormal (H := F) g).toMonoidHom ha
    exact Subgroup.mem_map_of_mem F.subtype hmem⟩
  have hQ_le : Q ≤ Subgroup.pCore p G :=
    Subgroup.le_pCore_of_normal_of_isPGroup (P.isPGroup.map F.subtype)
  have hP_card : Nat.card P = p ^ (Nat.card F).factorization p := Sylow.card_eq_multiplicity P
  have hpos : 0 < (Nat.card F).factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp Nat.card_pos.ne' hdvd
  have hP_gt1 : 1 < Nat.card P := hP_card ▸ one_lt_pow₀ hp.one_lt hpos.ne'
  have hP_ne : (P : Subgroup F) ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Subgroup.card_bot] at hP_gt1; omega
  obtain ⟨⟨a, haP⟩, ha1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hP_ne
  exact fun hbot ↦ ha1 <| by
    have hmem : (a : G) ∈ Subgroup.pCore p G := hQ_le (Subgroup.mem_map_of_mem F.subtype haP)
    rw [hbot] at hmem
    exact Subtype.ext (Subtype.ext (Subgroup.mem_bot.mp hmem))

/-- Dedekind's modular law for subgroups: if $F \trianglelefteq G$ and $F \le Y$, then
$(F \sqcup H) \sqcap Y = F \sqcup (H \sqcap Y)$. -/
theorem sup_inf_assoc_of_le_subgroup {G : Type*} [Group G]
    {F H Y : Subgroup G} [F.Normal] (hFY : F ≤ Y) :
    (F ⊔ H) ⊓ Y = F ⊔ (H ⊓ Y) := by
  apply le_antisymm
  · intro y ⟨hyFH, hyY⟩
    have hy_mul : y ∈ (F : Set G) * (H : Set G) := by
      rw [← Subgroup.normal_mul]; exact hyFH
    rcases Set.mem_mul.mp hy_mul with ⟨f, hf, h, hh, rfl⟩
    have hhY : h ∈ H ⊓ Y := ⟨hh, by simpa using Y.mul_mem (Y.inv_mem (hFY hf)) hyY⟩
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hf) (Subgroup.mem_sup_right hhY)
  · exact le_inf (sup_le le_sup_left (inf_le_left.trans le_sup_right)) (sup_le hFY inf_le_right)

/-- If $B \le N_G(A)$ and both $A, B$ are $\pi$-subgroups, then $A \sqcup B$ is a $\pi$-subgroup. -/
theorem isPiGroup_sup_of_le_normalizer {G : Type*} [Group G] (π : Set ℕ)
    {A B : Subgroup G} (hA : IsPiGroup π A) (hB : IsPiGroup π B)
    (hBA : B ≤ Subgroup.normalizer (A : Set G)) :
    IsPiGroup π (A ⊔ B : Subgroup G) := by
  let U : Subgroup G := A ⊔ B
  let AU : Subgroup U := A.subgroupOf U
  let BU : Subgroup U := B.subgroupOf U
  have hAU_norm : AU.Normal := ⟨fun a ha u ↦ by
    have hu_norm : u.1 ∈ Subgroup.normalizer (A : Set G) :=
      sup_le Subgroup.le_normalizer hBA u.2
    exact (Subgroup.mem_normalizer_iff.mp hu_norm a.1).mp ha⟩
  have hsup_U : AU ⊔ BU = ⊤ := by
    rw [eq_top_iff]
    intro u _
    have hu : u.1 ∈ (A : Set G) * (B : Set G) := by
      rw [← ArePermutable.coe_sup_eq_mul (ArePermutable.of_le_normalizer_right hBA)]
      exact u.2
    rcases Set.mem_mul.mp hu with ⟨a, ha, b, hb, hab⟩
    have hu_eq : u = (⟨a, Subgroup.mem_sup_left ha⟩ : U) * ⟨b, Subgroup.mem_sup_right hb⟩ :=
      Subtype.ext hab.symm
    rw [hu_eq]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)
  have hAU_pi : IsPiGroup π AU := hA.of_injective
    { toFun := fun a ↦ ⟨a.1.1, a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : A ↦ (x : G)) h))
  have hBU_pi : IsPiGroup π BU := hB.of_injective
    { toFun := fun b ↦ ⟨b.1.1, b.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : B ↦ (x : G)) h))
  have htop_pi : IsPiGroup π (⊤ : Subgroup U) := hsup_U ▸ hAU_pi.sup_of_normal_left hBU_pi
  exact htop_pi.of_equiv Subgroup.topEquiv

/-- If $F \trianglelefteq G$ satisfies $F \sqcup H = \top$ and no prime in $\pi'$ divides $|F|$,
then every Hall $\pi'$-subgroup of $H$ embeds as a Hall $\pi'$-subgroup of $G$. -/
theorem isHallPiSubgroup_in_normal_sup {G : Type*} [Group G] [Finite G]
    {F H : Subgroup G} [F.Normal] (hsup : F ⊔ H = ⊤) (π' : Set ℕ)
    (hπ' : ∀ p ∈ π', p.Prime → ¬ p ∣ Nat.card F)
    {L₀ : Subgroup H} (hL₀ : L₀.IsHallPiSubgroup π') :
    (L₀.map H.subtype).IsHallPiSubgroup π' := by
  have hH_idx_dvd : H.index ∣ Nat.card F := by
    let F_sub : Subgroup F := H.subgroupOf F
    let φ : F ⧸ F_sub → G ⧸ H := Quotient.lift (fun f : F ↦ (f.1 : G ⧸ H)) fun a b hab ↦
      QuotientGroup.eq.mpr ((QuotientGroup.leftRel_apply (s := F_sub)).mp hab)
    have hφ_surj : Function.Surjective φ := fun q ↦ by
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      have hg : g ∈ (F : Set G) * (H : Set G) := by
        rw [← Subgroup.normal_mul, hsup]; exact Subgroup.mem_top g
      rcases Set.mem_mul.mp hg with ⟨f, hf, h, hh, rfl⟩
      refine ⟨(⟨f, hf⟩ : F), QuotientGroup.eq.mpr ?_⟩
      change f⁻¹ * (f * h) ∈ H
      have h2 : f⁻¹ * (f * h) = h := by group
      rwa [h2]
    have hφ_inj : Function.Injective φ := fun a b hab ↦ by
      obtain ⟨fa, rfl⟩ := Quotient.exists_rep a
      obtain ⟨fb, rfl⟩ := Quotient.exists_rep b
      change (fa.1 : G ⧸ H) = (fb.1 : G ⧸ H) at hab
      exact Quotient.sound ((QuotientGroup.leftRel_apply (s := F_sub)).mpr
        ((QuotientGroup.eq (s := H)).mp hab))
    have hcard_eq : Nat.card (G ⧸ H) = Nat.card (F ⧸ F_sub) :=
      Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm
    have hdvd_F : Nat.card (F ⧸ F_sub) ∣ Nat.card F := by
      have hlag := Subgroup.card_mul_index F_sub
      rw [Subgroup.index_eq_card] at hlag
      exact ⟨Nat.card F_sub, by rw [← hlag, mul_comm]⟩
    rw [Subgroup.index_eq_card, hcard_eq]
    exact hdvd_F
  rw [Subgroup.isHallPiSubgroup_iff_of_finite] at hL₀ ⊢
  let L := L₀.map H.subtype
  have hL_pi : IsPiGroup π' L := hL₀.1.map H.subtype
  have hL_card : Nat.card L = Nat.card L₀ :=
    Nat.card_congr (Subgroup.equivMapOfInjective L₀ H.subtype H.subtype_injective).symm.toEquiv
  have hidx_eq : L.index = H.index * L₀.index := by
    have h1 := Subgroup.card_mul_index L
    have h2 := Subgroup.card_mul_index H
    have h3 := Subgroup.card_mul_index L₀
    rw [hL_card] at h1
    nlinarith [Nat.card_pos (α := L₀)]
  refine ⟨hL_pi, fun p hp hpπ hdvd ↦ ?_⟩
  rw [hidx_eq] at hdvd
  rcases hp.dvd_mul.mp hdvd with hpH | hpL₀
  · exact hπ' p hpπ hp (hpH.trans hH_idx_dvd)
  · exact hL₀.2 p hp hpπ hpL₀

/-- If $\langle x \rangle$ is not a $t$-group for a prime $t$, then some prime $r \ne t$ divides
$o(x)$. -/
theorem exists_prime_dvd_not_eq_of_not_isPGroup {G : Type*} [Group G] [Finite G]
    {t : ℕ} (ht : t.Prime) {x : G} (hx : ¬ IsPGroup t (Subgroup.zpowers x)) :
    ∃ r : ℕ, r.Prime ∧ r ≠ t ∧ r ∣ orderOf x := by
  have : Fact t.Prime := ⟨ht⟩
  by_contra hall
  push Not at hall
  have hpow : ∀ n : ℕ, 0 < n → (∀ r : ℕ, r.Prime → r ∣ n → r = t) → ∃ k : ℕ, n = t ^ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnpos hdiv
      rcases Nat.eq_or_lt_of_le hnpos with rfl | hn1
      · exact ⟨0, by simp⟩
      · have hr_dvd : n.minFac ∣ n := Nat.minFac_dvd n
        have hr_p : n.minFac.Prime := Nat.minFac_prime hn1.ne'
        have hr_eq : n.minFac = t := hdiv n.minFac hr_p hr_dvd
        rw [hr_eq] at hr_dvd
        have hlt : n / t < n := Nat.div_lt_self hnpos ht.one_lt
        have hpos' : 0 < n / t := Nat.div_pos (Nat.le_of_dvd hnpos hr_dvd) ht.pos
        obtain ⟨k, hk⟩ :=
          ih (n / t) hlt hpos' fun r hr hdn ↦ hdiv r hr (hdn.trans (Nat.div_dvd_of_dvd hr_dvd))
        refine ⟨k + 1, ?_⟩
        rw [pow_succ', ← hk, Nat.mul_div_cancel' hr_dvd]
  obtain ⟨k, hk⟩ := hpow (orderOf x) (orderOf_pos x) fun r hr hdvd ↦ by
    by_contra hrt; exact hall r hr hrt hdvd
  exact hx (IsPGroup.of_card (by rw [Nat.card_zpowers, hk]))

/-- Any element normalizing $T$ also normalizes the embedded centre $Z(T)$. -/
theorem mem_normalizer_centerMap {G : Type*} [Group G] {T : Subgroup G} {h : G}
    (hh : h ∈ Subgroup.normalizer (T : Set G)) :
    h ∈ Subgroup.normalizer (((Subgroup.center T).map T.subtype : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro z
  have hconj : ∀ (u : G), u ∈ Subgroup.normalizer (T : Set G) →
      ∀ w ∈ (Subgroup.center T).map T.subtype, u * w * u⁻¹ ∈ (Subgroup.center T).map T.subtype := by
    intro u hu w hw
    rcases Subgroup.mem_map.mp hw with ⟨a, ha, rfl⟩
    have hua : u * a.1 * u⁻¹ ∈ T := (Subgroup.mem_normalizer_iff.mp hu a.1).mp a.2
    refine Subgroup.mem_map.mpr ⟨⟨u * a.1 * u⁻¹, hua⟩, ?_, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro b
    apply Subtype.ext
    have hub : u⁻¹ * b.1 * u ∈ T := by
      simpa using (Subgroup.mem_normalizer_iff.mp
        ((Subgroup.normalizer (T : Set G)).inv_mem hu) b.1).mp b.2
    have hcomm : (u⁻¹ * b.1 * u) * a.1 = a.1 * (u⁻¹ * b.1 * u) :=
      congrArg Subtype.val (Subgroup.mem_center_iff.mp ha ⟨u⁻¹ * b.1 * u, hub⟩)
    change b.1 * (u * a.1 * u⁻¹) = (u * a.1 * u⁻¹) * b.1
    calc b.1 * (u * a.1 * u⁻¹) = u * ((u⁻¹ * b.1 * u) * a.1) * u⁻¹ := by group
      _ = u * (a.1 * (u⁻¹ * b.1 * u)) * u⁻¹ := by rw [hcomm]
      _ = (u * a.1 * u⁻¹) * b.1 := by group
  refine ⟨hconj h hh z, fun hz ↦ ?_⟩
  have h1 := hconj h⁻¹ ((Subgroup.normalizer (T : Set G)).inv_mem hh) (h * z * h⁻¹) hz
  have hrew : h⁻¹ * (h * z * h⁻¹) * (h⁻¹)⁻¹ = z := by group
  rwa [hrew] at h1

/-- Normalizer of a conjugate subgroup equals the conjugate of the normalizer. -/
theorem mem_normalizer_conj_smul_iff {G : Type*} [Group G] (g : G) (T : Subgroup G) (y : G) :
    y ∈ Subgroup.normalizer ((MulAut.conj g • T : Subgroup G) : Set G) ↔
      y ∈ MulAut.conj g • Subgroup.normalizer (T : Set G) := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro hy z
    have hz := hy (g * z * g⁻¹)
    have hmem : ∀ w : G, g * w * g⁻¹ ∈ (MulAut.conj g • T : Subgroup G) ↔ w ∈ T := fun w ↦ by
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
      have heq : g⁻¹ * (g * w * g⁻¹) * g = w := by group
      rw [heq]
    have hconj : y * (g * z * g⁻¹) * y⁻¹ = g * ((g⁻¹ * y * g) * z * (g⁻¹ * y * g)⁻¹) * g⁻¹ := by
      group
    rw [hconj, hmem, hmem] at hz
    exact hz
  · intro hy w
    have hz := hy (g⁻¹ * w * g)
    have hmem : ∀ u : G, g⁻¹ * u * g ∈ T ↔ u ∈ (MulAut.conj g • T : Subgroup G) := fun u ↦ by
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
    have hconj : (g⁻¹ * y * g) * (g⁻¹ * w * g) * (g⁻¹ * y * g)⁻¹ = g⁻¹ * (y * w * y⁻¹) * g := by
      group
    rw [hconj, hmem, hmem] at hz
    exact hz

/-- Centre of a conjugate subgroup equals the conjugate of the centre. -/
theorem center_conj_smul_eq {G : Type*} [Group G] (g : G) (T : Subgroup G) :
    (Subgroup.center (MulAut.conj g • T : Subgroup G)).map (MulAut.conj g • T).subtype =
      MulAut.conj g • ((Subgroup.center T).map T.subtype) := by
  ext z
  simp only [Subgroup.mem_map, Subgroup.coe_subtype, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    MulAut.smul_def, MulAut.conj_inv_apply, Subgroup.mem_center_iff]
  constructor
  · rintro ⟨⟨w, hw⟩, hwZ, rfl⟩
    have hwT : g⁻¹ * w * g ∈ T := by
      have hw' := hw
      rwa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
        at hw'
    refine ⟨⟨g⁻¹ * w * g, hwT⟩, fun b ↦ Subtype.ext ?_, by group⟩
    have hgb : g * b.1 * g⁻¹ ∈ (MulAut.conj g • T : Subgroup G) :=
      Subgroup.smul_mem_pointwise_smul b.1 (MulAut.conj g) T b.2
    have hc : (g * b.1 * g⁻¹) * w = w * (g * b.1 * g⁻¹) :=
      congrArg Subtype.val (hwZ ⟨g * b.1 * g⁻¹, hgb⟩)
    change b.1 * (g⁻¹ * w * g) = (g⁻¹ * w * g) * b.1
    calc b.1 * (g⁻¹ * w * g) = g⁻¹ * ((g * b.1 * g⁻¹) * w) * g := by group
      _ = g⁻¹ * (w * (g * b.1 * g⁻¹)) * g := by rw [hc]
      _ = (g⁻¹ * w * g) * b.1 := by group
  · rintro ⟨⟨u, hu⟩, huZ, hu_eq⟩
    have hgu : g * u * g⁻¹ ∈ (MulAut.conj g • T : Subgroup G) :=
      Subgroup.smul_mem_pointwise_smul u (MulAut.conj g) T hu
    have hu_eq' : u = g⁻¹ * z * g := hu_eq
    have hz_eq : z = g * u * g⁻¹ := by
      calc z = g * (g⁻¹ * z * g) * g⁻¹ := by group
        _ = g * u * g⁻¹ := by rw [hu_eq']
    refine ⟨⟨g * u * g⁻¹, hgu⟩, fun b ↦ Subtype.ext ?_, hz_eq.symm⟩
    have hgb : g⁻¹ * b.1 * g ∈ T := by
      have hb := b.2
      rwa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
        at hb
    have hc : (g⁻¹ * b.1 * g) * u = u * (g⁻¹ * b.1 * g) :=
      congrArg Subtype.val (huZ ⟨g⁻¹ * b.1 * g, hgb⟩)
    change b.1 * (g * u * g⁻¹) = (g * u * g⁻¹) * b.1
    calc b.1 * (g * u * g⁻¹) = g * ((g⁻¹ * b.1 * g) * u) * g⁻¹ := by group
      _ = g * (u * (g⁻¹ * b.1 * g)) * g⁻¹ := by rw [hc]
      _ = (g * u * g⁻¹) * b.1 := by group

private lemma normal_of_isCyclic_subgroup {U : Type*} [Group U]
    {X N_U : Subgroup U} (hXN : X ≤ N_U) (hcyc : IsCyclic N_U)
    (hN_def : N_U = Subgroup.normalizer (X : Set U)) :
    Subgroup.normalizer (N_U : Set U) = N_U := by
  apply le_antisymm ?_ Subgroup.le_normalizer
  intro u hu
  rw [hN_def, Subgroup.mem_normalizer_iff]
  let X' : Subgroup N_U := X.subgroupOf N_U
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := N_U)
  let φ : MulAut N_U :=
    { toFun := fun a ↦ ⟨u * a.1 * u⁻¹, (Subgroup.mem_normalizer_iff.mp hu a.1).mp a.2⟩
      invFun := fun a ↦ ⟨u⁻¹ * a.1 * u, by
        simpa using (Subgroup.mem_normalizer_iff.mp
          ((Subgroup.normalizer (N_U : Set U)).inv_mem hu) a.1).mp a.2⟩
      left_inv := fun a ↦ Subtype.ext (by group)
      right_inv := fun a ↦ Subtype.ext (by group)
      map_mul' := fun a b ↦ Subtype.ext (by
        change u * (a.1 * b.1) * u⁻¹ = (u * a.1 * u⁻¹) * (u * b.1 * u⁻¹); group) }
  have hX'_inv : ∀ (ψ : MulAut N_U), ∀ a ∈ X', ψ a ∈ X' := fun ψ a ha ↦ by
    obtain ⟨k, hk⟩ := hg (ψ g)
    obtain ⟨m, hm⟩ := hg a
    have ha_eq : ψ a = a ^ k := by
      rw [← hm, map_zpow, ← hk, ← zpow_mul, mul_comm, zpow_mul]
    rw [ha_eq]
    exact X'.zpow_mem ha k
  intro x
  constructor
  · intro hx
    exact hX'_inv φ ⟨x, hXN hx⟩ hx
  · intro hx
    have hxN : u * x * u⁻¹ ∈ N_U := hXN hx
    have hinv := hX'_inv φ.symm ⟨u * x * u⁻¹, hxN⟩ hx
    have heq : (φ.symm ⟨u * x * u⁻¹, hxN⟩).1 = x := by
      change u⁻¹ * (u * x * u⁻¹) * u = x; group
    change (φ.symm ⟨u * x * u⁻¹, hxN⟩).1 ∈ X at hinv
    rwa [heq] at hinv

/-! ### 2. Claims (1)–(3.5) for Any Minimal Normal Subgroup -/

/-- Claims (1)–(3.5) for any minimal normal subgroup $M \le G$ under the contradiction assumption
that $\mathrm{edist}_{\Gamma(G)}(x, x^*) > 6$ and $G$ is not a Frobenius group. -/
theorem minimalNormal_obstruction_claims {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hfrob : ¬ ∃ C : Subgroup G, TauCeti.IsFrobeniusComplement C)
    {x xStar : NonTrivialElem G}
    (hx_dist : (6 : ℕ∞) < (normalisingGraph G).edist x xStar)
    {M : Subgroup G} (hM : PaperLib.Subgroup.IsMinimalNormal M) :
    setEdist (normalisingGraph G) x (subgroupVerts M) ≤ 3 ∧
      setEdist (normalisingGraph G) xStar (subgroupVerts M) ≤ 3 ∧
      (2 : ℕ∞) < setEdist (normalisingGraph G) x
        (subgroupVerts (Subgroup.centralizer (M : Set G))) ∧
      (2 : ℕ∞) < setEdist (normalisingGraph G) xStar
        (subgroupVerts (Subgroup.centralizer (M : Set G))) ∧
      (∀ y : NonTrivialElem G, y.1 ∈ Subgroup.zpowers x.1 → (orderOf y.1).Prime →
        Subgroup.centralizer ({y.1} : Set G) ⊓ Subgroup.centralizer (M : Set G) = ⊥) ∧
      (∀ y : NonTrivialElem G, y.1 ∈ Subgroup.zpowers xStar.1 → (orderOf y.1).Prime →
        Subgroup.centralizer ({y.1} : Set G) ⊓ Subgroup.centralizer (M : Set G) = ⊥) ∧
      Subgroup.fittingSubgroup G = Subgroup.centralizer (M : Set G) ∧
      Nat.Coprime (orderOf x.1) (Nat.card (Subgroup.fittingSubgroup G)) ∧
      Nat.Coprime (orderOf xStar.1) (Nat.card (Subgroup.fittingSubgroup G)) := by
  have hxM : setEdist (normalisingGraph G) x (subgroupVerts M) ≤ 3 :=
    (setEdist_minimalNormal_le_three_or_frobenius hM x).resolve_right hfrob
  have hxStarM : setEdist (normalisingGraph G) xStar (subgroupVerts M) ≤ 3 :=
    (setEdist_minimalNormal_le_three_or_frobenius hM xStar).resolve_right hfrob
  have hM_ne : (subgroupVerts M).Nonempty := subgroupVerts_nonempty hM.ne_bot
  obtain ⟨n₀, hn₀M, hn₀_ed⟩ := exists_edist_eq_setEdist (normalisingGraph G) x hM_ne
  obtain ⟨nStar₀, hnStar₀M, hnStar₀_ed⟩ := exists_edist_eq_setEdist (normalisingGraph G) xStar hM_ne
  have hn₀_le3 : (normalisingGraph G).edist x n₀ ≤ 3 := hn₀_ed ▸ hxM
  have hnStar₀_le3 : (normalisingGraph G).edist xStar nStar₀ ≤ 3 := hnStar₀_ed ▸ hxStarM
  have hclm1_x : (2 : ℕ∞) < setEdist (normalisingGraph G) x
      (subgroupVerts (Subgroup.centralizer (M : Set G))) := by
    by_contra hle
    have hle2 : setEdist (normalisingGraph G) x
        (subgroupVerts (Subgroup.centralizer (M : Set G))) ≤ 2 := not_lt.mp hle
    have hC_ne : (subgroupVerts (Subgroup.centralizer (M : Set G))).Nonempty := by
      refine ⟨n₀, ?_⟩
      rw [mem_subgroupVerts, Subgroup.mem_centralizer_iff]
      intro m hm
      exact congrArg Subtype.val (hM.isMulCommutative_of_isSolvable.1.1 ⟨m, hm⟩ ⟨n₀.1, hn₀M⟩)
    obtain ⟨z, hzC, hz_ed⟩ := exists_edist_eq_setEdist (normalisingGraph G) x hC_ne
    have hxz : (normalisingGraph G).edist x z ≤ 2 := hz_ed ▸ hle2
    have hznStar : (normalisingGraph G).edist z nStar₀ ≤ 1 :=
      normalisingGraph_edist_le_one_of_commute
        ((Subgroup.mem_centralizer_iff.mp hzC nStar₀.1 hnStar₀M).symm)
    have hnStar_xStar : (normalisingGraph G).edist nStar₀ xStar ≤ 3 := by
      rw [SimpleGraph.edist_comm]; exact hnStar₀_le3
    have htot : (normalisingGraph G).edist x xStar ≤ 6 := calc
      (normalisingGraph G).edist x xStar
          ≤ (normalisingGraph G).edist x z + (normalisingGraph G).edist z xStar :=
            (normalisingGraph G).edist_triangle
      _ ≤ (normalisingGraph G).edist x z +
            ((normalisingGraph G).edist z nStar₀ + (normalisingGraph G).edist nStar₀ xStar) :=
            add_le_add le_rfl (normalisingGraph G).edist_triangle
      _ ≤ 2 + (1 + 3) := add_le_add hxz (add_le_add hznStar hnStar_xStar)
      _ = 6 := rfl
    exact not_lt_of_ge htot hx_dist
  have hclm1_xStar : (2 : ℕ∞) < setEdist (normalisingGraph G) xStar
      (subgroupVerts (Subgroup.centralizer (M : Set G))) := by
    by_contra hle
    have hle2 : setEdist (normalisingGraph G) xStar
        (subgroupVerts (Subgroup.centralizer (M : Set G))) ≤ 2 := not_lt.mp hle
    have hC_ne : (subgroupVerts (Subgroup.centralizer (M : Set G))).Nonempty := by
      refine ⟨nStar₀, ?_⟩
      rw [mem_subgroupVerts, Subgroup.mem_centralizer_iff]
      intro m hm
      exact congrArg Subtype.val
        (hM.isMulCommutative_of_isSolvable.1.1 ⟨m, hm⟩ ⟨nStar₀.1, hnStar₀M⟩)
    obtain ⟨z, hzC, hz_ed⟩ := exists_edist_eq_setEdist (normalisingGraph G) xStar hC_ne
    have hxStar_z : (normalisingGraph G).edist xStar z ≤ 2 := hz_ed ▸ hle2
    have hzn₀ : (normalisingGraph G).edist z n₀ ≤ 1 :=
      normalisingGraph_edist_le_one_of_commute
        ((Subgroup.mem_centralizer_iff.mp hzC n₀.1 hn₀M).symm)
    have htot : (normalisingGraph G).edist x xStar ≤ 6 := by
      rw [SimpleGraph.edist_comm]
      calc (normalisingGraph G).edist xStar x
          ≤ (normalisingGraph G).edist xStar z + (normalisingGraph G).edist z x :=
            (normalisingGraph G).edist_triangle
        _ ≤ (normalisingGraph G).edist xStar z +
              ((normalisingGraph G).edist z n₀ + (normalisingGraph G).edist n₀ x) :=
            add_le_add le_rfl (normalisingGraph G).edist_triangle
        _ ≤ 2 + (1 + 3) := add_le_add hxStar_z
              (add_le_add hzn₀ (SimpleGraph.edist_comm (G := normalisingGraph G) ▸ hn₀_le3))
        _ = 6 := rfl
    exact not_lt_of_ge htot hx_dist
  have hclm2_aux : ∀ {u : NonTrivialElem G},
      (2 : ℕ∞) < setEdist (normalisingGraph G) u
        (subgroupVerts (Subgroup.centralizer (M : Set G))) →
      ∀ y : NonTrivialElem G, y.1 ∈ Subgroup.zpowers u.1 → (orderOf y.1).Prime →
        Subgroup.centralizer ({y.1} : Set G) ⊓ Subgroup.centralizer (M : Set G) = ⊥ := by
    intro u hu_gt2 y hy_mem _
    rw [Subgroup.eq_bot_iff_forall]
    intro z hz
    by_contra hz1
    have huy : (normalisingGraph G).edist u y ≤ 1 :=
      normalisingGraph_edist_le_one_of_mem_zpowers hy_mem
    have hcomm_yz : Commute y.1 z :=
      Subgroup.mem_centralizer_iff.mp hz.1 y.1 (Set.mem_singleton y.1)
    have hyz : (normalisingGraph G).edist y ⟨z, hz1⟩ ≤ 1 :=
      normalisingGraph_edist_le_one_of_commute hcomm_yz
    have huz : (normalisingGraph G).edist u ⟨z, hz1⟩ ≤ 2 :=
      ((normalisingGraph G).edist_triangle.trans (add_le_add huy hyz)).trans (by norm_num)
    exact not_lt_of_ge (setEdist_le_of_mem (h := ⟨z, hz1⟩) hz.2 huz) hu_gt2
  have hclm2_x := hclm2_aux hclm1_x
  have hclm2_xStar := hclm2_aux hclm1_xStar
  have hclm3 : Subgroup.fittingSubgroup G = Subgroup.centralizer (M : Set G) := by
    have : M.Normal := hM.normal
    have hC_norm : (Subgroup.centralizer (M : Set G)).Normal := Subgroup.normal_centralizer
    obtain ⟨y, hy_ord, hy_mem⟩ := exists_prime_order_mem_zpowers x
    have hy_norm_C : y.1 ∈ Subgroup.normalizer (Subgroup.centralizer (M : Set G) : Set G) :=
      Subgroup.normalizer_eq_top_iff.mpr hC_norm ▸ Subgroup.mem_top y.1
    have hCN_nilp : Group.IsNilpotent (Subgroup.centralizer (M : Set G)) :=
      (isNilpotent_subgroup_of_fixedPointFree_conj hy_norm_C hy_ord (hclm2_x y hy_mem hy_ord)).1
    have hCN_le_F : Subgroup.centralizer (M : Set G) ≤ Subgroup.fittingSubgroup G :=
      Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent (N := Subgroup.centralizer (M : Set G))
    let F := Subgroup.fittingSubgroup G
    have hMF : M ≤ F := hM.le_fittingSubgroup_of_isSolvable
    have hM_sub_ne : M.subgroupOf F ≠ ⊥ := by
      intro hbot
      obtain ⟨⟨m, hmM⟩, hm1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hM.ne_bot
      have h1 : (⟨m, hMF hmM⟩ : F) = 1 := Subgroup.mem_bot.mp (hbot ▸ hmM)
      exact hm1 (Subtype.ext (congrArg Subtype.val h1 : m = 1))
    have hinf_Z_ne : M.subgroupOf F ⊓ Subgroup.center F ≠ ⊥ :=
      Group.IsNilpotent.inf_center_ne_bot_of_normal hM_sub_ne
    let L : Subgroup G := (M.subgroupOf F ⊓ Subgroup.center F).map F.subtype
    have hL_le_M : L ≤ M := fun _ hg ↦ by
      rcases Subgroup.mem_map.mp hg with ⟨a, ha, rfl⟩; exact ha.1
    have hL_ne : L ≠ ⊥ := fun hbot ↦ hinf_Z_ne <|
      (Subgroup.eq_bot_iff_forall _).mpr fun a ha ↦
        Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem F.subtype ha))
    have hL_norm : L.Normal := ⟨fun _ hg u ↦ by
      rcases Subgroup.mem_map.mp hg with ⟨a, ha, rfl⟩
      have huF : u * a.1 * u⁻¹ ∈ F :=
        (Subgroup.instNormalFittingSubgroup (G := G)).conj_mem a.1 a.2 u
      refine Subgroup.mem_map.mpr ⟨⟨u * a.1 * u⁻¹, huF⟩, ⟨‹M.Normal›.conj_mem a.1 ha.1 u, ?_⟩, rfl⟩
      change (⟨u * a.1 * u⁻¹, huF⟩ : F) ∈ Subgroup.center F
      rw [Subgroup.mem_center_iff]
      intro b
      apply Subtype.ext
      have hubF : u⁻¹ * b.1 * u ∈ F := by
        simpa using (Subgroup.instNormalFittingSubgroup (G := G)).conj_mem b.1 b.2 u⁻¹
      have hcomm' : (u⁻¹ * b.1 * u) * a.1 = a.1 * (u⁻¹ * b.1 * u) :=
        congrArg Subtype.val (Subgroup.mem_center_iff.mp ha.2 ⟨u⁻¹ * b.1 * u, hubF⟩)
      change b.1 * (u * a.1 * u⁻¹) = (u * a.1 * u⁻¹) * b.1
      calc b.1 * (u * a.1 * u⁻¹) = u * ((u⁻¹ * b.1 * u) * a.1) * u⁻¹ := by group
        _ = u * (a.1 * (u⁻¹ * b.1 * u)) * u⁻¹ := by rw [hcomm']
        _ = (u * a.1 * u⁻¹) * b.1 := by group⟩
    have hL_eq_M : L = M := (hM.eq_bot_or_eq_self hL_norm hL_le_M).resolve_left hL_ne
    have hF_le_CM : F ≤ Subgroup.centralizer (M : Set G) := fun f hf ↦ by
      rw [Subgroup.mem_centralizer_iff]
      intro m hm
      rcases Subgroup.mem_map.mp (hL_eq_M ▸ hm) with ⟨a, ha, rfl⟩
      exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp ha.2 ⟨f, hf⟩)).symm
    exact le_antisymm hF_le_CM hCN_le_F
  have hclm35_aux : ∀ {u : NonTrivialElem G},
      (∀ y : NonTrivialElem G, y.1 ∈ Subgroup.zpowers u.1 → (orderOf y.1).Prime →
        Subgroup.centralizer ({y.1} : Set G) ⊓ Subgroup.centralizer (M : Set G) = ⊥) →
      Nat.Coprime (orderOf u.1) (Nat.card (Subgroup.fittingSubgroup G)) := by
    intro u hclm2_u
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hgcd
    let r := (Nat.gcd (orderOf u.1) (Nat.card (Subgroup.fittingSubgroup G))).minFac
    have hr : r.Prime := Nat.minFac_prime hgcd
    have : Fact r.Prime := ⟨hr⟩
    have hr_dvd_u : r ∣ orderOf u.1 := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hr_dvd_F : r ∣ Nat.card (Subgroup.fittingSubgroup G) :=
      (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    let k : ℕ := orderOf u.1 / r
    have hord_y : orderOf (u.1 ^ k) = r := by
      rw [orderOf_pow u.1, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hr_dvd_u),
        Nat.div_div_self hr_dvd_u (orderOf_pos u.1).ne']
    have hy_ne : u.1 ^ k ≠ 1 := fun h1 ↦ hr.ne_one (by rw [← hord_y, h1, orderOf_one])
    let y : NonTrivialElem G := ⟨u.1 ^ k, hy_ne⟩
    have hy_mem : y.1 ∈ Subgroup.zpowers u.1 := Subgroup.pow_mem _ (Subgroup.mem_zpowers u.1) k
    have hy_ord : (orderOf y.1).Prime := by rw [show orderOf y.1 = r from hord_y]; exact hr
    have hOr_ne : Subgroup.pCore r G ≠ ⊥ := pCore_ne_bot_of_prime_dvd_fitting hr hr_dvd_F
    have hOr_norm : (Subgroup.pCore r G).Normal := Subgroup.instNormalPCore r
    have hOr_p : IsPGroup r (Subgroup.pCore r G) := Subgroup.isPGroup_pCore r G
    have hy_p : IsPGroup r (Subgroup.zpowers y.1) :=
      IsPGroup.of_card (by rw [Nat.card_zpowers, hord_y, pow_one])
    let P : Subgroup G := Subgroup.pCore r G ⊔ Subgroup.zpowers y.1
    have hP_p : IsPGroup r P := (isPiGroup_singleton_iff_isPGroup (p := r)).mp
      (isPiGroup_sup_of_le_normalizer {r} (isPiGroup_singleton_iff_isPGroup.mpr hOr_p)
        (isPiGroup_singleton_iff_isPGroup.mpr hy_p)
        (Subgroup.normalizer_eq_top_iff.mpr hOr_norm ▸ le_top))
    have : Group.IsNilpotent P := hP_p.isNilpotent
    have hOr_sub_ne : (Subgroup.pCore r G).subgroupOf P ≠ ⊥ := by
      intro hbot
      obtain ⟨⟨z, hz⟩, hz1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hOr_ne
      have hz_ne : z ≠ 1 := fun h1 ↦ hz1 (Subtype.ext h1)
      have hzP : z ∈ P := Subgroup.mem_sup_left hz
      have h1 : (⟨z, hzP⟩ : P) = 1 :=
        Subgroup.mem_bot.mp (hbot ▸ (hz : (⟨z, hzP⟩ : P) ∈ (Subgroup.pCore r G).subgroupOf P))
      exact hz_ne (congrArg Subtype.val h1)
    have hinf_ne : (Subgroup.pCore r G).subgroupOf P ⊓ Subgroup.center P ≠ ⊥ :=
      Group.IsNilpotent.inf_center_ne_bot_of_normal hOr_sub_ne
    obtain ⟨⟨⟨z, hzP⟩, hz_mem⟩, hz1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hinf_ne
    have hz_ne : z ≠ 1 := fun h1 ↦ hz1 (Subtype.ext (Subtype.ext h1))
    have hcomm_yz : y.1 * z = z * y.1 := congrArg Subtype.val
      (Subgroup.mem_center_iff.mp hz_mem.2
        ⟨y.1, Subgroup.mem_sup_right (Subgroup.mem_zpowers y.1)⟩)
    have hzC : z ∈ Subgroup.centralizer ({y.1} : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro a ha
      rw [Set.mem_singleton_iff.mp ha]
      exact hcomm_yz
    have hzF : z ∈ Subgroup.centralizer (M : Set G) :=
      hclm3 ▸ Subgroup.pCore_le_fittingSubgroup hz_mem.1
    exact hz_ne (Subgroup.mem_bot.mp (hclm2_u y hy_mem hy_ord ▸ ⟨hzC, hzF⟩))
  exact ⟨hxM, hxStarM, hclm1_x, hclm1_xStar, hclm2_x, hclm2_xStar, hclm3,
    hclm35_aux hclm2_x, hclm35_aux hclm2_xStar⟩

/-! ### 3. Claims (6) and (7) Factored Across Both Conjugates -/

/-- An element $x \in N_G(S)$ at distance $> 2$ from $F(G)$ cannot be a $t$-element when
$t \notin \pi(F(G))$ and $Z(S)$ is non-cyclic. -/
theorem not_isPGroup_of_mem_normalizer {G : Type*} [Group G] [Finite G]
    {N S : Subgroup G} (hN : PaperLib.Subgroup.IsMinimalNormal N) {p t : ℕ}
    (hp : p.Prime) (ht : t.Prime)
    (hpt : t ≠ p) (hNelem : N.IsElemAbelian p)
    (hS_p : IsPGroup t S) (ht_not_F : ¬ t ∣ Nat.card (Subgroup.fittingSubgroup G))
    (hF_eq : Subgroup.fittingSubgroup G = Subgroup.centralizer (N : Set G))
    (hS_nc : ¬ IsCyclic (Subgroup.center S))
    {x : NonTrivialElem G} (hx_norm : x.1 ∈ Subgroup.normalizer (S : Set G))
    (hx_gt2 : (2 : ℕ∞) < setEdist (normalisingGraph G) x
      (subgroupVerts (Subgroup.fittingSubgroup G)))
    (hNF : N ≤ Subgroup.fittingSubgroup G) :
    ¬ IsPGroup t (Subgroup.zpowers x.1) := by
  intro hx_p
  have : N.Normal := hN.normal
  have : Fact t.Prime := ⟨ht⟩
  obtain ⟨y, hy_ord, hy_mem⟩ := exists_prime_order_mem_zpowers x
  have hy_t : orderOf y.1 = t := by
    obtain ⟨k, hk⟩ := hx_p ⟨y.1, hy_mem⟩
    have hpow : y.1 ^ (t ^ k) = 1 := congrArg Subtype.val hk
    exact (Nat.prime_dvd_prime_iff_eq hy_ord ht).mp
      (hy_ord.dvd_of_dvd_pow (orderOf_dvd_of_pow_eq_one hpow))
  by_cases ht2 : t = 2
  · have hyN : setEdist (normalisingGraph G) y (subgroupVerts N) ≤ 1 :=
      setEdist_minimalNormal_le_one_of_involution hN y (ht2 ▸ hy_t)
    obtain ⟨n, hnN, hn_ed⟩ :=
      exists_edist_eq_setEdist (normalisingGraph G) y (subgroupVerts_nonempty hN.ne_bot)
    have hxy : (normalisingGraph G).edist x y ≤ 1 :=
      normalisingGraph_edist_le_one_of_mem_zpowers hy_mem
    have hxn : (normalisingGraph G).edist x n ≤ 2 :=
      ((normalisingGraph G).edist_triangle.trans (add_le_add hxy (hn_ed ▸ hyN))).trans (by norm_num)
    exact not_lt_of_ge (setEdist_le_of_mem (h := n) (hNF hnN) hxn) hx_gt2
  · let Z : Subgroup G := (Subgroup.center S).map S.subtype
    have hZ_p : IsPGroup t Z := (hS_p.to_subgroup (Subgroup.center S)).map S.subtype
    have hx_norm_Z : x.1 ∈ Subgroup.normalizer (Z : Set G) := mem_normalizer_centerMap hx_norm
    let U : Subgroup G := Z ⊔ Subgroup.zpowers x.1
    have hU_p : IsPGroup t U := (isPiGroup_singleton_iff_isPGroup (p := t)).mp <|
      isPiGroup_sup_of_le_normalizer {t} (isPiGroup_singleton_iff_isPGroup.mpr hZ_p)
        (isPiGroup_singleton_iff_isPGroup.mpr hx_p) (Subgroup.zpowers_le.mpr hx_norm_Z)
    let X_U : Subgroup U := (Subgroup.zpowers x.1).subgroupOf U
    let N_U : Subgroup U := Subgroup.normalizer (X_U : Set U)
    have hN_U_cyc : IsCyclic N_U := by
      by_contra hnc
      have hyU : y.1 ∈ U := Subgroup.mem_sup_right hy_mem
      have hyN_mem : (⟨y.1, hyU⟩ : U) ∈ N_U := by
        rw [Subgroup.mem_normalizer_iff]
        intro a
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy_mem
        have hcomm : Commute y.1 a.1 → y.1 * a.1 * y.1⁻¹ = a.1 := fun hc ↦ by
          rw [hc.eq]; group
        constructor
        · intro ha
          have ha_zpow : a.1 ∈ Subgroup.zpowers x.1 := ha
          obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp ha_zpow
          have hcy : Commute y.1 a.1 := by
            rw [← hk, ← hm]; exact (Commute.refl x.1).zpow_left k |>.zpow_right m
          have hmul : ((⟨y.1, hyU⟩ * a * ⟨y.1, hyU⟩⁻¹ : U) : G) = a.1 := hcomm hcy
          change ((⟨y.1, hyU⟩ * a * ⟨y.1, hyU⟩⁻¹ : U) : G) ∈ Subgroup.zpowers x.1
          rwa [hmul]
        · intro ha
          have h1 : y.1 * a.1 * y.1⁻¹ ∈ Subgroup.zpowers x.1 := ha
          have hy_comm_conj : Commute y.1 (y.1 * a.1 * y.1⁻¹) := by
            obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp h1
            rw [← hj, ← hk]
            exact (Commute.refl x.1).zpow_left k |>.zpow_right j
          have ha_eq : y.1 * a.1 * y.1⁻¹ = a.1 := mul_left_cancel <| by
            calc y.1 * (y.1 * a.1 * y.1⁻¹) = (y.1 * a.1 * y.1⁻¹) * y.1 := hy_comm_conj.eq
              _ = y.1 * a.1 := by group
          change a.1 ∈ Subgroup.zpowers x.1
          rwa [← ha_eq]
      let y_N : N_U := ⟨⟨y.1, hyU⟩, hyN_mem⟩
      have hyN_ord : orderOf y_N = t := by
        have h1 : orderOf y_N = orderOf y.1 := by
          calc orderOf y_N = orderOf (y_N : U) := (Subgroup.orderOf_coe y_N).symm
            _ = orderOf y.1 := (Subgroup.orderOf_coe (y_N : U)).symm
        rwa [h1]
      obtain ⟨l, _, _, _, hE_ea, hE_card, hE_nc⟩ :=
        exists_elemAbelian_sq_containing_of_not_isCyclic ht ht2 (hU_p.to_subgroup N_U) hnc hyN_ord
      let E : Subgroup N_U := Subgroup.closure ({y_N, l} : Set N_U)
      let ι : N_U →* G := U.subtype.comp N_U.subtype
      have hι_inj : Function.Injective ι := U.subtype_injective.comp N_U.subtype_injective
      let Q : Subgroup G := E.map ι
      let eEQ : E ≃* Q :=
        MulEquiv.ofBijective ((ι.comp E.subtype).codRestrict Q fun a ↦ ⟨a.1, a.2, rfl⟩)
          ⟨fun _ _ h ↦ Subtype.ext (hι_inj (congrArg (fun q : Q ↦ (q : G)) h)),
            fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩
      have hQ_comm : IsMulCommutative Q := ⟨⟨fun a b ↦ eEQ.symm.injective
        (by rw [map_mul, map_mul]; exact hE_ea.isMulCommutative.1.1 _ _)⟩⟩
      have hQ_p : IsPGroup t Q := (IsPGroup.of_card hE_card).of_surjective eEQ eEQ.surjective
      have hQ_nc : ¬ IsCyclic Q :=
        fun _ ↦ hE_nc (isCyclic_of_surjective eEQ.symm eEQ.symm.surjective)
      have hQ_faith : Q ⊓ Subgroup.centralizer (N : Set G) = ⊥ := by
        rw [← hF_eq]
        obtain ⟨k, hk⟩ := hQ_p.exists_card_eq
        have hcop : Nat.Coprime (t ^ k) (Nat.card (Subgroup.fittingSubgroup G)) :=
          (ht.coprime_iff_not_dvd.mpr ht_not_F).pow_left k
        exact Subgroup.eq_bot_of_card_eq _ (Nat.eq_one_of_dvd_coprimes hcop
          (hk ▸ Subgroup.card_dvd_of_le inf_le_left) (Subgroup.card_dvd_of_le inf_le_right))
      obtain ⟨s, hsQ, hs1, m, hmN, hm1, hcomm_sm⟩ :=
        exists_mem_centralizer_ne_one_of_not_isCyclic_abelian hp ht hpt.symm hNelem hN.ne_bot hQ_p
          hQ_nc hQ_faith
      have hs_norm : s ∈ Subgroup.normalizer (Subgroup.zpowers x.1 : Set G) := by
        rcases Subgroup.mem_map.mp hsQ with ⟨a, _, rfl⟩
        rw [Subgroup.mem_normalizer_iff]
        intro g
        constructor
        · intro hg
          exact (Subgroup.mem_normalizer_iff.mp a.2 ⟨g, Subgroup.mem_sup_right hg⟩).mp hg
        · intro hg
          have hmem_U : a.1.1 * g * a.1.1⁻¹ ∈ U := Subgroup.mem_sup_right hg
          have hgU : g ∈ U := by
            have heq : g = a.1.1⁻¹ * (a.1.1 * g * a.1.1⁻¹) * a.1.1 := by group
            exact heq ▸ U.mul_mem (U.mul_mem (U.inv_mem a.1.2) hmem_U) a.1.2
          exact (Subgroup.mem_normalizer_iff.mp a.2 ⟨g, hgU⟩).mpr hg
      have hxs : (normalisingGraph G).edist x ⟨s, hs1⟩ ≤ 1 :=
        normalisingGraph_edist_le_one_of_mem_normalizer hs_norm
      have hsm : (normalisingGraph G).edist ⟨s, hs1⟩ ⟨m, hm1⟩ ≤ 1 :=
        normalisingGraph_edist_le_one_of_commute hcomm_sm
      have hxm : (normalisingGraph G).edist x ⟨m, hm1⟩ ≤ 2 :=
        ((normalisingGraph G).edist_triangle.trans (add_le_add hxs hsm)).trans (by norm_num)
      exact not_lt_of_ge
        (setEdist_le_of_mem (H := subgroupVerts (Subgroup.fittingSubgroup G))
          (h := ⟨m, hm1⟩) (hNF hmN) hxm) hx_gt2
    have : Group.IsNilpotent U := hU_p.isNilpotent
    have hnorm_N_U : Subgroup.normalizer (N_U : Set U) = N_U :=
      normal_of_isCyclic_subgroup Subgroup.le_normalizer hN_U_cyc rfl
    have hN_U_top : N_U = ⊤ :=
      (@normalizerCondition_iff_only_full_group_self_normalizing U _).mp
        (@Group.normalizerCondition_of_isNilpotent U _ _) N_U hnorm_N_U
    have hU_cyc : IsCyclic U := isCyclic_of_surjective _
      ((MulEquiv.subgroupCongr hN_U_top).trans Subgroup.topEquiv).surjective
    have hZU_cyc : IsCyclic (Z.subgroupOf U) := Subgroup.isCyclic (Z.subgroupOf U)
    have hZ_cyc : IsCyclic Z := isCyclic_of_surjective _
      (Subgroup.subgroupOfEquivOfLe (le_sup_left : Z ≤ U)).surjective
    exact hS_nc (isCyclic_of_surjective _
      (Subgroup.equivMapOfInjective (Subgroup.center S) S.subtype
        S.subtype_injective).symm.surjective)

/-- If $y \in N_G(S)$ has prime order $r \ne t$, with $\gcd(r, |F(G)|) = 1$,
$t \notin \pi(F(G))$, and $C_G(y) \cap C_G(N) = 1$, then $Z(S) \le C_G(y)$. -/
theorem center_le_centralizer_of_prime_order {G : Type*} [Group G] [Finite G]
    {N S : Subgroup G} [N.Normal] {p t r : ℕ} (hp : p.Prime) (ht : t.Prime) (hr : r.Prime)
    (hpt : t ≠ p) (hpr : r ≠ p) (htr : t ≠ r) (hNelem : N.IsElemAbelian p)
    (hS_p : IsPGroup t S) (ht_not_F : ¬ t ∣ Nat.card (Subgroup.fittingSubgroup G))
    (hF_eq : Subgroup.fittingSubgroup G = Subgroup.centralizer (N : Set G))
    {y : NonTrivialElem G} (hy_ord : orderOf y.1 = r)
    (hy_norm : y.1 ∈ Subgroup.normalizer (S : Set G))
    (hy_F_cop : Nat.Coprime (orderOf y.1) (Nat.card (Subgroup.fittingSubgroup G)))
    (hy_clm2 : Subgroup.centralizer ({y.1} : Set G) ⊓ Subgroup.centralizer (N : Set G) = ⊥) :
    (Subgroup.center S).map S.subtype ≤ Subgroup.centralizer ({y.1} : Set G) := by
  let Z : Subgroup G := (Subgroup.center S).map S.subtype
  let X : Subgroup G := Subgroup.zpowers y.1
  by_contra hnot
  have hX_nc : ¬ (X ≤ Subgroup.centralizer (Z : Set G)) := fun hle ↦ hnot fun z hz ↦ by
    rw [Subgroup.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    exact (Subgroup.mem_centralizer_iff.mp (hle (Subgroup.mem_zpowers y.1)) z hz).symm
  have hZ_p : IsPGroup t Z := (hS_p.to_subgroup (Subgroup.center S)).map S.subtype
  have hX_p : IsPGroup r X := by
    have : Fact r.Prime := ⟨hr⟩
    exact IsPGroup.of_card (by rw [Nat.card_zpowers, hy_ord, pow_one])
  have hX_card : Nat.card X = r := by rw [Nat.card_zpowers, hy_ord]
  have hX_norm : X ≤ Subgroup.normalizer (Z : Set G) :=
    Subgroup.zpowers_le.mpr (mem_normalizer_centerMap hy_norm)
  have hZ_comm : IsMulCommutative Z := ⟨⟨fun a b ↦ by
    rcases Subgroup.mem_map.mp a.2 with ⟨a', ha', haEq⟩
    rcases Subgroup.mem_map.mp b.2 with ⟨b', _, hbEq⟩
    apply Subtype.ext
    change a.1 * b.1 = b.1 * a.1
    rw [← haEq, ← hbEq]
    exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp ha' b')).symm⟩⟩
  have hZX_pi : IsPiGroup ({t, r} : Set ℕ) (Z ⊔ X : Subgroup G) :=
    isPiGroup_sup_of_le_normalizer {t, r}
      (((isPiGroup_singleton_iff_isPGroup (hp := ⟨ht⟩)).mpr hZ_p).mono
        (Set.singleton_subset_iff.mpr (Set.mem_insert t {r})))
      (((isPiGroup_singleton_iff_isPGroup (hp := ⟨hr⟩)).mpr hX_p).mono
        (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem t rfl)))
      hX_norm
  have hZX_faith : (Z ⊔ X) ⊓ Subgroup.centralizer (N : Set G) = ⊥ := by
    rw [← hF_eq, Subgroup.eq_bot_iff_forall]
    intro z hz
    by_contra hz1
    have hq_ex : ∃ q : ℕ, q.Prime ∧ q ∣ orderOf z := by
      have hne1 : orderOf z ≠ 1 := mt orderOf_eq_one_iff.mp hz1
      exact ⟨(orderOf z).minFac, Nat.minFac_prime hne1, Nat.minFac_dvd _⟩
    obtain ⟨q, hq, hqdvd⟩ := hq_ex
    have hq_tr : q ∈ ({t, r} : Set ℕ) := by
      have hord_eq : orderOf (⟨z, hz.1⟩ : ↥(Z ⊔ X)) = orderOf z :=
        (Subgroup.orderOf_coe (⟨z, hz.1⟩ : ↥(Z ⊔ X))).symm
      exact hZX_pi.mem_of_prime_dvd_orderOf hq (hord_eq ▸ hqdvd)
    have hq_F : q ∣ Nat.card (Subgroup.fittingSubgroup G) :=
      hqdvd.trans (Subgroup.orderOf_coe (⟨z, hz.2⟩ : Subgroup.fittingSubgroup G) ▸
        orderOf_dvd_natCard _)
    rcases hq_tr with rfl | rfl
    · exact ht_not_F hq_F
    · exact hr.ne_one (Nat.eq_one_of_dvd_coprimes (hy_ord ▸ hy_F_cop) dvd_rfl hq_F)
  obtain ⟨n, hnN, hn1, hcomm_n⟩ :=
    aschbacher_subgroup_exists_centralizer_ne_bot hp ht hr hpt.symm hpr.symm htr hNelem
      hZ_p hX_card hX_norm hX_nc hZX_faith (fun _ ↦ hZ_comm)
  have hnC : n ∈ Subgroup.centralizer ({y.1} : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro a ha
    rw [Set.mem_singleton_iff.mp ha]
    exact hcomm_n y.1 (Subgroup.mem_zpowers y.1)
  have hnF : n ∈ Subgroup.centralizer (N : Set G) := by
    have hCN : N ≤ Subgroup.centralizer (N : Set G) := fun a ha b hb ↦
      congrArg Subtype.val (hNelem.isMulCommutative.1.1 ⟨b, hb⟩ ⟨a, ha⟩)
    exact hCN hnN
  exact hn1 (Subgroup.mem_bot.mp (hy_clm2 ▸ ⟨hnC, hnF⟩))

end Papers.arxiv_2411_19837
