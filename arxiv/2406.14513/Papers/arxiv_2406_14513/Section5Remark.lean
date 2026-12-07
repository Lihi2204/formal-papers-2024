module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamín García, Alberto G.
   Raggi-Cárdenas, "On fibered Burnside rings, fiber change maps and cyclic fiber groups",
   arXiv:2406.14513, https://arxiv.org/abs/2406.14513v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14513.Section5Conductors
public import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Section 5 (Part 4): Remark 5.8 on Conductor Ratios and Upper Bounds

This module formalizes Remark 5.8 of Benjamín García and Alberto G. Raggi-Cárdenas,
*On fibered Burnside rings, fiber change maps and cyclic fiber groups* (`arXiv:2406.14513`,
lines 609–615):

1. **Unconditional index divisibility and conductor ratio (`cyclicConductorRatio`)**: for any
   $n \ge 1$ (without requiring $(n, \mathrm{exp}(G)/n) = 1$),
   $[N_G(H, h H^{[n]}) : H^{[n]}] \mid c^{G,n}_{H,h}$, and the quotient
   $r^{G,n}_{H,h} := c^{G,n}_{H,h} / [N_G(H, h H^{[n]}) : H^{[n]}]$ is a positive divisor of
   $[H^{[n]} : H']_0$.
2. **Top case characterization (`mem_integralBurnsideSubring_top_iff`,
   `cyclicConductorRatio_top_eq_sInf`)**: for $(H, h H^{[n]}) = (G, g G^{[n]})$,
   $r^{G,n}_{G,g}$ is the least positive integer $t$ such that
   $t \, y_g \in \rho(B_{\mathcal{O}}^{C_n}(G))$, equivalently the least positive integer $t$ such
   that $[N_G(L) : L] \mid \mu(L, G) [G : L G^{[n]}] t$ for every normal subgroup
   $L \trianglelefteq G$ with $g \in L G^{[n]}$.
3. **General upper bound (`cyclicConductorRatioUpperBound`)**: defining
   $$u^{G,n}_{H,h} := \mathrm{lcm}\left\{
     \frac{[K H^{[n]} : K H']_0}{([H : K H^{[n]}], [K H^{[n]} : K H'])_0} \;\middle|\;
     K \trianglelefteq H,\; h \in K H^{[n]}\right\},$$
   we prove $r^{G,n}_{H,h} \mid r^{H,n}_{H,h} \mid u^{G,n}_{H,h} \mid [H^{[n]} : H']_0$, and when
   $n \mid \mathrm{exp}(G)$ with $(n, \mathrm{exp}(G)/n) = 1$, we have
   $([H : K H^{[n]}], [K H^{[n]} : K H']) = 1$ for all $K \le H$ and
   $u^{G,n}_{H,h} = [H^{[n]} : H']_0 = r^{G,n}_{H,h}$.

## Source correspondence

- `main.tex` (`\S 5`, Remark 5.8, lines 609–615):
  - `relIndex_stabilizer_dvd_cyclicConductor`, `cyclicConductorRatio`, `cyclicConductorRatio_def`,
    `cyclicConductorRatio_mul`, `cyclicConductorRatio_pos`, `cyclicConductorRatio_dvd_radical`:
    lines 610–611.
  - `relIndex_stabilizer_top_eq_index_exponentResidual`, `mem_integralBurnsideSubring_top_iff`,
    `cyclicConductorRatio_top_eq_sInf`: lines 611–612.
  - `cyclicConductorRatioUpperBound`, `cyclicConductorRatioUpperBound_def`,
    `cyclicConductorRatioUpperBound_pos`, `cyclicConductorRatio_dvd_top`,
    `cyclicConductorRatio_top_dvd_upperBound`, `cyclicConductorRatio_dvd_upperBound`,
    `upperBound_dvd_radical`, `coprime_index_sup_exponentResidual_relIndex`,
    `cyclicConductorRatioUpperBound_eq_radical_of_coprime`: lines 613–615.

## Formalization Notes

None.
-/

public section

open scoped Pointwise BigOperators commutatorElement
open UniqueFactorizationMonoid

universe u

namespace Papers.arxiv_2406_14513

open RepresentationTheory

/-! ### 1. Unconditional Index Divisibility and Conductor Ratio $r^{G,n}_{H,h}$ -/

section ConductorRatio

private lemma relIndex_map_exponentResidual_pos {G : Type u} [Group G] [Finite G] (n : ℕ)
    (H : Subgroup G) (h : H) :
    let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
    0 < ((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer := by
  let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
  let _ : Finite p.stabilizer := Subtype.finite
  let _ : Finite (↥p.stabilizer ⧸
      ((Subgroup.exponentResidual H n).map H.subtype).subgroupOf p.stabilizer) :=
    Quotient.finite _
  exact Nat.card_pos

/-- Unconditional index divisibility: for any $n \ge 1$ and $(H, h H^{[n]}) \in
\mathcal{D}_G^{C_n}$, $[N_G(H, h H^{[n]}) : H^{[n]}]$ divides the conductor $c^{G,n}_{H,h}$. -/
theorem relIndex_stabilizer_dvd_cyclicConductor (K : Type*) (G : Type u)
    [Field K] [CharZero K] [Group G] [Finite G] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity K n] (H : Subgroup G) (h : H) :
    let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
    ((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer ∣
      cyclicConductor K G n H h := by
  let _ : Finite H := Subtype.finite
  let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
  let r : ℕ := ((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer
  let c : ℕ := cyclicConductor K G n H h
  have hc_mem := cyclicConductor_smul_mem K G n H h
  have hcoeff_triv :
      ((c : K) • cyclicPrimitiveIdempotent K G n H h).coeff (SubcharacterOrbit.mk ⟨H, 1⟩) =
        (c : K) / (r : K) := by
    rw [FiberedBurnsideAlgebra.coeff_smul, coeff_cyclicPrimitiveIdempotent_trivial, div_eq_mul_inv]
  have hr_pos : 0 < r := relIndex_map_exponentResidual_pos n H h
  have hmem_div : ((c : ℤ) : K) / (r : K) ∈ (integralClosure ℤ K).toSubring := by
    rw [Int.cast_natCast, ← hcoeff_triv]
    exact hc_mem _
  exact_mod_cast int_dvd_of_div_mem_integralClosure hr_pos hmem_div

/-- The conductor ratio
$r^{G,n}_{H,h} := c^{G,n}_{H,h} / [N_G(H, h H^{[n]}) : H^{[n]}]$. -/
@[expose] noncomputable def cyclicConductorRatio (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (H : Subgroup G) (h : H) : ℕ :=
  let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
  cyclicConductor K G n H h /
    ((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer

/-- Unfolding lemma for `cyclicConductorRatio`. -/
theorem cyclicConductorRatio_def (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (H : Subgroup G) (h : H) :
    cyclicConductorRatio K G n H h =
      let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
      cyclicConductor K G n H h /
        ((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer :=
  rfl

/-- Product identity $r^{G,n}_{H,h} \cdot [N_G(H, h H^{[n]}) : H^{[n]}] = c^{G,n}_{H,h}$. -/
theorem cyclicConductorRatio_mul (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (H : Subgroup G) (h : H) :
    let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
    cyclicConductorRatio K G n H h *
      ((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer =
      cyclicConductor K G n H h := by
  rw [cyclicConductorRatio_def]
  exact Nat.div_mul_cancel (relIndex_stabilizer_dvd_cyclicConductor K G n H h)

/-- Positivity $0 < r^{G,n}_{H,h}$. -/
theorem cyclicConductorRatio_pos (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (H : Subgroup G) (h : H) :
    0 < cyclicConductorRatio K G n H h := by
  have hmul := cyclicConductorRatio_mul K G n H h
  dsimp only at hmul
  have hpos : 0 < cyclicConductor K G n H h := cyclicConductor_pos K G n H h
  rw [← hmul] at hpos
  exact Nat.pos_of_mul_pos_right hpos

/-- Unconditional upper divisibility: $r^{G,n}_{H,h}$ divides $[H^{[n]} : H']_0$. -/
theorem cyclicConductorRatio_dvd_radical (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (H : Subgroup G) (h : H) :
    cyclicConductorRatio K G n H h ∣
      radical ((_root_.commutator H).relIndex (Subgroup.exponentResidual H n)) := by
  let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
  let rIdx : ℕ := ((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer
  have hr_pos : 0 < rIdx := relIndex_map_exponentResidual_pos n H h
  have hdvd := cyclicConductor_dvd_index_mul_radical K G n H h
  dsimp only at hdvd
  have hmul : cyclicConductorRatio K G n H h * rIdx = cyclicConductor K G n H h :=
    cyclicConductorRatio_mul K G n H h
  rw [← hmul, mul_comm rIdx] at hdvd
  exact (Nat.mul_dvd_mul_iff_right hr_pos).mp hdvd

end ConductorRatio

/-! ### 2. Top Case Characterization (`(H, h H^{[n]}) = (G, g G^{[n]})`) -/

section TopCharacterization

/-- In the top case $(G, g G^{[n]})$, the stabilizer relative index
$[N_G(G, g G^{[n]}) : G^{[n]}]$ equals $[G : G^{[n]}]$. -/
theorem relIndex_stabilizer_top_eq_index_exponentResidual (G : Type u) [Group G]
    (n : ℕ) (g : G) :
    let p : CyclicDualPair G n :=
      ⟨⊤, QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup G) n)
        ⟨g, Subgroup.mem_top g⟩⟩
    ((Subgroup.exponentResidual (⊤ : Subgroup G) n).map
      (⊤ : Subgroup G).subtype).relIndex p.stabilizer =
      (Subgroup.exponentResidual G n).index := by
  let p : CyclicDualPair G n :=
    ⟨⊤, QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup G) n)
      ⟨g, Subgroup.mem_top g⟩⟩
  have hmap :
      (Subgroup.exponentResidual (⊤ : Subgroup G) n).map (⊤ : Subgroup G).subtype =
        Subgroup.exponentResidual G n := by
    change (Subgroup.exponentResidual (⊤ : Subgroup G) n).map
        (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toMonoidHom =
      Subgroup.exponentResidual G n
    exact MulEquiv.map_exponentResidual Subgroup.topEquiv n
  have hstab : p.stabilizer = ⊤ := eq_top_iff.mpr (CyclicDualPair.subgroup_le_stabilizer p)
  change ((Subgroup.exponentResidual (⊤ : Subgroup G) n).map
      (⊤ : Subgroup G).subtype).relIndex p.stabilizer =
    (Subgroup.exponentResidual G n).index
  rw [hmap, hstab, Subgroup.relIndex_top_right]

private lemma mul_intCast_mem_mul_subring_iff {K : Type*} [Field K] [CharZero K]
    {m : ℤ} {d : ℕ} (hd : 0 < d) {u : Kˣ}
    (hu : (u : K) ∈ (integralClosure ℤ K).toSubring)
    (huinv : ((u⁻¹ : Kˣ) : K) ∈ (integralClosure ℤ K).toSubring) :
    (((m : K) * (u : K)) ∈
        ((d : K) * ·) '' ((integralClosure ℤ K).toSubring : Set K)) ↔
      (d : ℤ) ∣ m := by
  let R₀ := (integralClosure ℤ K).toSubring
  have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  constructor
  · rintro ⟨r, hr, hEq⟩
    have hmul_inv : ((m : K) * (u : K)) * ((u⁻¹ : Kˣ) : K) = (d : K) * (r * ((u⁻¹ : Kˣ) : K)) := by
      dsimp only at hEq
      rw [← mul_assoc, hEq]
    have hu_cancel : (u : K) * ((u⁻¹ : Kˣ) : K) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [mul_assoc, hu_cancel, mul_one] at hmul_inv
    have hdiv : (m : K) / (d : K) = r * ((u⁻¹ : Kˣ) : K) :=
      div_eq_of_eq_mul hdK (by rw [hmul_inv, mul_comm])
    have hdiv_mem : (m : K) / (d : K) ∈ R₀ := hdiv ▸ R₀.mul_mem hr huinv
    exact int_dvd_of_div_mem_integralClosure hd hdiv_mem
  · rintro ⟨k, rfl⟩
    refine ⟨(k : K) * (u : K), R₀.mul_mem (intCast_mem R₀ k) hu, ?_⟩
    push_cast
    ring

/-- Boltje integrality characterization for the twisted ghost element $t \cdot y_g$:
for $t \in \mathbb{Z}$, $t \, y_g \in \rho(B_{\mathcal{O}}^{C_n}(G))$ if and only if
$[N_G(L) : L] \mid \mu(L, G) [G : L G^{[n]}] t$ for every $L \trianglelefteq G$ such that
$g \in L G^{[n]}$. -/
theorem mem_integralBurnsideSubring_top_iff (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (g : G) (t : ℤ) :
    (t : K) • ghostIntegralTopIdempotent K G n g ∈
        Set.range (fun a : integralBurnsideSubring (integralClosure ℤ K).toSubring G
          ↥(Subgroup.nTorsion Kˣ n) ↦ markAlgHom K G ↥(Subgroup.nTorsion Kˣ n) a.1) ↔
      let _ := Classical.decEq (Subgroup G)
      let _ : LocallyFiniteOrder (Subgroup G) :=
        @Fintype.toLocallyFiniteOrder (Subgroup G) _ (Fintype.ofFinite (Subgroup G))
          (fun _ _ ↦ Classical.propDecidable _) (fun _ _ ↦ Classical.propDecidable _)
      ∀ L : Subgroup G, L.Normal → g ∈ L ⊔ Subgroup.exponentResidual G n →
        (L.relIndex (Subgroup.normalizer (L : Set G)) : ℤ) ∣
          IncidenceAlgebra.mu ℤ L ⊤ *
            ((L ⊔ Subgroup.exponentResidual G n).index : ℤ) * t := by
  classical
  let C := ↥(Subgroup.nTorsion Kˣ n)
  let _ : Finite C := Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K n
  let _ : Finite ↥(Subgroup.nTorsion C (Monoid.exponent G)) := Subtype.finite
  let _ := hasEnoughRootsOfUnity_nTorsion_units K G n
  let _ : Finite (G →* C) :=
    Finite.of_injective (DFunLike.coe : (G →* C) → _) DFunLike.coe_injective
  let _ := Fintype.ofFinite (G →* C)
  let _ : Finite (Subcharacter G C) := finite_subcharacter_of_nTorsion
  let _ := Fintype.ofFinite (Subcharacter G C)
  let _ := Classical.decEq (Subgroup G)
  let _ : LocallyFiniteOrder (Subgroup G) :=
    @Fintype.toLocallyFiniteOrder (Subgroup G) _ (Fintype.ofFinite (Subgroup G))
      (fun _ _ ↦ Classical.propDecidable _) (fun _ _ ↦ Classical.propDecidable _)
  let R₀ := (integralClosure ℤ K).toSubring
  rw [boltje_integrality_iff R₀]
  dsimp only
  have hsum_char : ∀ (p : Subcharacter G C)
      (hnorm : (⊤ : Subgroup G) ≤ p.stabilizer)
      (hext : p.hom ∈ (MonoidHom.domRestrictHom p.subgroup C).range),
      let S_p := Finset.univ.filter (fun q : Subcharacter G C ↦
        ∃ (h : p.subgroup ≤ q.subgroup),
          q.subgroup ≤ p.stabilizer ∧ q.hom.comp (Subgroup.inclusion h) = p.hom)
      have hext_inv : p.hom⁻¹ ∈ (MonoidHom.domRestrictHom p.subgroup C).range := by
        obtain ⟨φ₀, hφ₀⟩ := hext
        refine ⟨φ₀⁻¹, MonoidHom.ext fun x ↦ ?_⟩
        change (φ₀ (p.subgroup.subtype x))⁻¹ = (p.hom x)⁻¹
        exact congrArg Inv.inv (DFunLike.congr_fun hφ₀ x)
      (∑ q ∈ S_p,
        ((IncidenceAlgebra.mu ℤ p.subgroup q.subgroup : ℤ) : K) *
          ghostCoeff ((t : K) • ghostIntegralTopIdempotent K G n g) q) =
      if hg : g ∈ p.subgroup ⊔ Subgroup.exponentResidual G n then
        ((IncidenceAlgebra.mu ℤ p.subgroup ⊤ *
          ((p.subgroup ⊔ Subgroup.exponentResidual G n).index : ℤ) * t : ℤ) : K) *
          ((mullerExtension p.subgroup n hext_inv ⟨g, hg⟩ : C) : Kˣ)
      else 0 := by
    intro p hnorm hext S_p hext_inv
    have hsum_top :
        (∑ q ∈ S_p, ((IncidenceAlgebra.mu ℤ p.subgroup q.subgroup : ℤ) : K) *
          ghostCoeff ((t : K) • ghostIntegralTopIdempotent K G n g) q) =
        ∑ q ∈ S_p.filter (fun q : Subcharacter G C ↦ q.subgroup = ⊤),
          ((IncidenceAlgebra.mu ℤ p.subgroup q.subgroup : ℤ) : K) *
            ghostCoeff ((t : K) • ghostIntegralTopIdempotent K G n g) q := by
      rw [← Finset.sum_filter_add_sum_filter_not S_p (fun q : Subcharacter G C ↦ q.subgroup = ⊤)]
      have hzero : (∑ q ∈ S_p.filter (fun q : Subcharacter G C ↦ ¬ q.subgroup = ⊤),
          ((IncidenceAlgebra.mu ℤ p.subgroup q.subgroup : ℤ) : K) *
            ghostCoeff ((t : K) • ghostIntegralTopIdempotent K G n g) q) = 0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hnot : q.subgroup ≠ ⊤ := (Finset.mem_filter.mp hq).2
        rw [ghostCoeff_smul, ghostCoeff_ghostIntegralTopIdempotent]
        simp [hnot]
      rw [hzero, add_zero]
    let resTop : (G →* C) ≃* ((⊤ : Subgroup G) →* C) :=
      { toFun := fun lam ↦ lam.comp (⊤ : Subgroup G).subtype
        invFun := fun ψ ↦
          { toFun := fun x ↦ ψ ⟨x, Subgroup.mem_top x⟩
            map_one' := map_one ψ
            map_mul' := fun _ _ ↦ map_mul ψ ⟨_, _⟩ ⟨_, _⟩ }
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    let eFib : {φ : G →* C // φ.comp p.subgroup.subtype = p.hom} ≃
        {q : Subcharacter G C // q ∈ S_p.filter (fun q : Subcharacter G C ↦ q.subgroup = ⊤)} :=
      { toFun := fun ⟨φ, hφ⟩ ↦
          ⟨⟨⊤, resTop φ⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨le_top, hnorm, MonoidHom.ext fun ⟨x, hx⟩ ↦
              DFunLike.congr_fun hφ ⟨x, hx⟩⟩⟩, rfl⟩⟩
        invFun := fun ⟨q, hq⟩ ↦
          have hq1 := Finset.mem_filter.mp hq
          have htop_q : q.subgroup = ⊤ := hq1.2
          ⟨{ toFun := fun x ↦ q.hom ⟨x, htop_q ▸ Subgroup.mem_top x⟩
             map_one' := map_one q.hom
             map_mul' := fun _ _ ↦ map_mul q.hom ⟨_, _⟩ ⟨_, _⟩ }, by
            obtain ⟨_, _, hcomp⟩ := (Finset.mem_filter.mp hq1.1).2
            exact MonoidHom.ext fun ⟨x, hx⟩ ↦
              (congrArg q.hom (Subtype.ext rfl)).trans
                (DFunLike.congr_fun hcomp ⟨x, hx⟩)⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (MonoidHom.ext fun _ ↦ rfl)
        right_inv := fun ⟨q, hq⟩ ↦ by
          have htop_q : q.subgroup = ⊤ := (Finset.mem_filter.mp hq).2
          apply Subtype.ext
          refine Subcharacter.ext htop_q.symm fun x _ hx2 ↦ by
            have : (⟨x, hx2⟩ : q.subgroup) = ⟨x, htop_q ▸ Subgroup.mem_top x⟩ := Subtype.ext rfl
            rw [this]
            rfl }
    have hfin_fib : Finite {φ : G →* C // φ.comp p.subgroup.subtype = p.hom} :=
      Finite.of_equiv _ eFib.symm
    let _ := Fintype.ofFinite {φ : G →* C // φ.comp p.subgroup.subtype = p.hom}
    have hsum_fib :
        (∑ q ∈ S_p.filter (fun q : Subcharacter G C ↦ q.subgroup = ⊤),
          ((IncidenceAlgebra.mu ℤ p.subgroup q.subgroup : ℤ) : K) *
            ghostCoeff ((t : K) • ghostIntegralTopIdempotent K G n g) q) =
        ((IncidenceAlgebra.mu ℤ p.subgroup ⊤ : ℤ) : K) * (t : K) *
          ∑ φ : {φ : G →* C // φ.comp p.subgroup.subtype = p.hom},
            (((φ.1 g : C) : Kˣ) : K)⁻¹ := by
      rw [← Finset.sum_coe_sort (S_p.filter (fun q : Subcharacter G C ↦ q.subgroup = ⊤)),
        Finset.mul_sum]
      refine Fintype.sum_equiv eFib.symm _ _ fun q ↦ ?_
      have htop_q : q.1.subgroup = ⊤ := (Finset.mem_filter.mp q.2).2
      rw [ghostCoeff_smul, ghostCoeff_ghostIntegralTopIdempotent]
      simp only [htop_q, ↓reduceDIte]
      exact (mul_assoc _ _ _).symm
    let eInv : {φ : G →* C // φ.comp p.subgroup.subtype = p.hom} ≃
        {φ : G →* C // φ.comp p.subgroup.subtype = p.hom⁻¹} :=
      { toFun := fun ⟨φ, hφ⟩ ↦ ⟨φ⁻¹, MonoidHom.ext fun x ↦ by
          change (φ (p.subgroup.subtype x))⁻¹ = (p.hom x)⁻¹
          exact congrArg Inv.inv (DFunLike.congr_fun hφ x)⟩
        invFun := fun ⟨φ, hφ⟩ ↦ ⟨φ⁻¹, MonoidHom.ext fun x ↦ by
          change (φ (p.subgroup.subtype x))⁻¹ = p.hom x
          have hx : φ (p.subgroup.subtype x) = (p.hom x)⁻¹ := DFunLike.congr_fun hφ x
          rw [hx, inv_inv]⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (inv_inv _)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (inv_inv _) }
    have hfin_inv : Finite {φ : G →* C // φ.comp p.subgroup.subtype = p.hom⁻¹} :=
      Finite.of_equiv _ eInv
    let _ := Fintype.ofFinite {φ : G →* C // φ.comp p.subgroup.subtype = p.hom⁻¹}
    have hsum_inv :
        (∑ φ : {φ : G →* C // φ.comp p.subgroup.subtype = p.hom},
          (((φ.1 g : C) : Kˣ) : K)⁻¹) =
        ∑ φ : {φ : G →* C // φ.comp p.subgroup.subtype = p.hom⁻¹},
          ((φ.1 g : Kˣ) : K) := by
      refine Fintype.sum_equiv eInv _ _ fun ⟨φ, _⟩ ↦ ?_
      change (((φ g : C) : Kˣ) : K)⁻¹ = (((φ⁻¹ g : C) : Kˣ) : K)
      rw [MonoidHom.inv_apply, Subgroup.coe_inv, Units.val_inv_eq_inv_val]
    rw [hsum_top, hsum_fib, hsum_inv, mullerLemma_part3 p.subgroup n hext_inv g]
    by_cases hg : g ∈ p.subgroup ⊔ Subgroup.exponentResidual G n
    · simp only [hg, ↓reduceDIte]
      push_cast
      ring
    · simp only [hg, ↓reduceDIte, mul_zero]
  constructor
  · intro hboltje L hL hg
    let p : Subcharacter G C := ⟨L, 1⟩
    have hnorm : (⊤ : Subgroup G) ≤ p.stabilizer := fun x _ ↦ by
      rw [Subcharacter.mem_stabilizer_iff]
      refine Subcharacter.ext (Subgroup.Normal.conj_smul_eq_self x L) fun _ _ _ ↦ rfl
    have hext : p.hom ∈ (MonoidHom.domRestrictHom p.subgroup C).range :=
      ⟨1, MonoidHom.ext fun _ ↦ rfl⟩
    have hp := hboltje p
    have hext_inv : p.hom⁻¹ ∈ (MonoidHom.domRestrictHom p.subgroup C).range := by
      obtain ⟨φ₀, hφ₀⟩ := hext
      refine ⟨φ₀⁻¹, MonoidHom.ext fun x ↦ ?_⟩
      change (φ₀ (p.subgroup.subtype x))⁻¹ = (p.hom x)⁻¹
      exact congrArg Inv.inv (DFunLike.congr_fun hφ₀ x)
    have hsum := hsum_char p hnorm hext
    dsimp only at hsum
    have hsum_val :
        (∑ q ∈ Finset.univ.filter (fun q : Subcharacter G C ↦
            ∃ (h : p.subgroup ≤ q.subgroup),
              q.subgroup ≤ p.stabilizer ∧ q.hom.comp (Subgroup.inclusion h) = p.hom),
          ((IncidenceAlgebra.mu ℤ p.subgroup q.subgroup : ℤ) : K) *
            ghostCoeff ((t : K) • ghostIntegralTopIdempotent K G n g) q) =
        ((IncidenceAlgebra.mu ℤ L ⊤ *
          ((L ⊔ Subgroup.exponentResidual G n).index : ℤ) * t : ℤ) : K) *
          ((mullerExtension p.subgroup n hext_inv ⟨g, hg⟩ : C) : Kˣ) := by
      rw [hsum]
      split_ifs with hg'
      · rfl
      · exact absurd hg hg'
    have hp' :
        (((IncidenceAlgebra.mu ℤ L ⊤ *
          ((L ⊔ Subgroup.exponentResidual G n).index : ℤ) * t : ℤ) : K) *
          ((mullerExtension p.subgroup n hext_inv ⟨g, hg⟩ : C) : Kˣ)) ∈
          ((p.subgroup.relIndex p.stabilizer : K) * ·) '' (R₀ : Set K) :=
      (congrArg (· ∈ ((p.subgroup.relIndex p.stabilizer : K) * ·) '' (R₀ : Set K))
        ((Finset.sum_congr (by ext q; simp) fun _ _ ↦ rfl).trans hsum_val)).mp hp
    have hstab_eq : p.stabilizer = ⊤ := eq_top_iff.mpr hnorm
    have hnorm_top : Subgroup.normalizer (L : Set G) = ⊤ :=
      Subgroup.normalizer_eq_top_iff.mpr hL
    have hrel_eq : p.subgroup.relIndex p.stabilizer =
        L.relIndex (Subgroup.normalizer (L : Set G)) := by
      change L.relIndex p.stabilizer = _
      rw [hstab_eq, hnorm_top]
    rw [hrel_eq] at hp'
    let d : ℕ := L.relIndex (Subgroup.normalizer (L : Set G))
    have hd_pos : 0 < d := by
      let _ : Finite (Subgroup.normalizer (L : Set G)) := Subtype.finite
      let _ : Finite (↥(Subgroup.normalizer (L : Set G)) ⧸
          L.subgroupOf (Subgroup.normalizer (L : Set G))) := Quotient.finite _
      exact Nat.card_pos
    let u : C := mullerExtension p.subgroup n hext_inv ⟨g, hg⟩
    have hu_mem : ((u : Kˣ) : K) ∈ R₀ := by
      have hu_pow : (u : Kˣ) ^ n = 1 := Subgroup.mem_nTorsion_iff.mp u.2
      have huK_pow : (((u : Kˣ) : K)) ^ n = 1 := by
        rw [← Units.val_pow_eq_pow_val, hu_pow, Units.val_one]
      exact IsIntegral.of_pow (NeZero.pos n) (huK_pow ▸ isIntegral_one)
    have huinv_mem : (((u : Kˣ)⁻¹ : Kˣ) : K) ∈ R₀ := by
      have hu_pow : ((u⁻¹ : C) : Kˣ) ^ n = 1 := Subgroup.mem_nTorsion_iff.mp u⁻¹.2
      have huK_pow : ((((u : Kˣ)⁻¹ : Kˣ) : K)) ^ n = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← Subgroup.coe_inv, hu_pow, Units.val_one]
      exact IsIntegral.of_pow (NeZero.pos n) (huK_pow ▸ isIntegral_one)
    exact (mul_intCast_mem_mul_subring_iff hd_pos hu_mem huinv_mem).mp hp'
  · intro hdvd p
    by_cases hnorm : (⊤ : Subgroup G) ≤ p.stabilizer
    · by_cases hext : p.hom ∈ (MonoidHom.domRestrictHom p.subgroup C).range
      · have hsum := hsum_char p hnorm hext
        dsimp only at hsum
        have hext_inv : p.hom⁻¹ ∈ (MonoidHom.domRestrictHom p.subgroup C).range := by
          obtain ⟨φ₀, hφ₀⟩ := hext
          refine ⟨φ₀⁻¹, MonoidHom.ext fun x ↦ ?_⟩
          change (φ₀ (p.subgroup.subtype x))⁻¹ = (p.hom x)⁻¹
          exact congrArg Inv.inv (DFunLike.congr_fun hφ₀ x)
        suffices hgoal :
            (if hg : g ∈ p.subgroup ⊔ Subgroup.exponentResidual G n then
              ((IncidenceAlgebra.mu ℤ p.subgroup ⊤ *
                ((p.subgroup ⊔ Subgroup.exponentResidual G n).index : ℤ) * t : ℤ) : K) *
                ((mullerExtension p.subgroup n hext_inv ⟨g, hg⟩ : C) : Kˣ)
            else 0) ∈ ((p.subgroup.relIndex p.stabilizer : K) * ·) '' (R₀ : Set K) from
          (congrArg (· ∈ ((p.subgroup.relIndex p.stabilizer : K) * ·) '' (R₀ : Set K))
            ((Finset.sum_congr (by ext q; simp) fun _ _ ↦ rfl).trans hsum)).mpr hgoal
        by_cases hg : g ∈ p.subgroup ⊔ Subgroup.exponentResidual G n
        · simp only [hg, ↓reduceDIte]
          have hstab_eq : p.stabilizer = ⊤ := eq_top_iff.mpr hnorm
          have hnorm_top : Subgroup.normalizer (p.subgroup : Set G) = ⊤ :=
            eq_top_iff.mpr (hstab_eq ▸ Subcharacter.stabilizer_le_normalizer p)
          have hp_norm : p.subgroup.Normal := Subgroup.normalizer_eq_top_iff.mp hnorm_top
          have hrel_eq : p.subgroup.relIndex p.stabilizer =
              p.subgroup.relIndex (Subgroup.normalizer (p.subgroup : Set G)) := by
            rw [hstab_eq, hnorm_top]
          rw [hrel_eq]
          let d : ℕ := p.subgroup.relIndex (Subgroup.normalizer (p.subgroup : Set G))
          have hd_pos : 0 < d := by
            let _ : Finite (Subgroup.normalizer (p.subgroup : Set G)) := Subtype.finite
            let _ : Finite (↥(Subgroup.normalizer (p.subgroup : Set G)) ⧸
                p.subgroup.subgroupOf (Subgroup.normalizer (p.subgroup : Set G))) :=
              Quotient.finite _
            exact Nat.card_pos
          let u : C := mullerExtension p.subgroup n hext_inv ⟨g, hg⟩
          have hu_mem : ((u : Kˣ) : K) ∈ R₀ := by
            have hu_pow : (u : Kˣ) ^ n = 1 := Subgroup.mem_nTorsion_iff.mp u.2
            have huK_pow : (((u : Kˣ) : K)) ^ n = 1 := by
              rw [← Units.val_pow_eq_pow_val, hu_pow, Units.val_one]
            exact IsIntegral.of_pow (NeZero.pos n) (huK_pow ▸ isIntegral_one)
          have huinv_mem : (((u : Kˣ)⁻¹ : Kˣ) : K) ∈ R₀ := by
            have hu_pow : ((u⁻¹ : C) : Kˣ) ^ n = 1 := Subgroup.mem_nTorsion_iff.mp u⁻¹.2
            have huK_pow : ((((u : Kˣ)⁻¹ : Kˣ) : K)) ^ n = 1 := by
              rw [← Units.val_pow_eq_pow_val, ← Subgroup.coe_inv, hu_pow, Units.val_one]
            exact IsIntegral.of_pow (NeZero.pos n) (huK_pow ▸ isIntegral_one)
          exact (mul_intCast_mem_mul_subring_iff hd_pos hu_mem huinv_mem).mpr
            (hdvd p.subgroup hp_norm hg)
        · simp only [hg, ↓reduceDIte]
          exact ⟨0, R₀.zero_mem, by simp⟩
      · have hemp : (Finset.univ.filter (fun q : Subcharacter G C ↦
            ∃ (h : p.subgroup ≤ q.subgroup),
              q.subgroup ≤ p.stabilizer ∧ q.hom.comp (Subgroup.inclusion h) = p.hom)).filter
            (fun q : Subcharacter G C ↦ q.subgroup = ⊤) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro q hq htop_q
          obtain ⟨_, _, hcomp⟩ := (Finset.mem_filter.mp hq).2
          apply hext
          refine ⟨{ toFun := fun x ↦ q.hom ⟨x, htop_q ▸ Subgroup.mem_top x⟩
                    map_one' := map_one q.hom
                    map_mul' := fun _ _ ↦ map_mul q.hom ⟨_, _⟩ ⟨_, _⟩ },
            MonoidHom.ext fun ⟨x, hx⟩ ↦
              (congrArg q.hom (Subtype.ext rfl)).trans (DFunLike.congr_fun hcomp ⟨x, hx⟩)⟩
        have hsum0 :
            (∑ q ∈ Finset.univ.filter (fun q : Subcharacter G C ↦
                ∃ (h : p.subgroup ≤ q.subgroup),
                  q.subgroup ≤ p.stabilizer ∧ q.hom.comp (Subgroup.inclusion h) = p.hom),
              ((IncidenceAlgebra.mu ℤ p.subgroup q.subgroup : ℤ) : K) *
                ghostCoeff ((t : K) • ghostIntegralTopIdempotent K G n g) q) = 0 := by
          rw [← Finset.sum_filter_add_sum_filter_not _ (fun q : Subcharacter G C ↦ q.subgroup = ⊤),
            hemp, Finset.sum_empty, zero_add]
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          have hnot : q.subgroup ≠ ⊤ := (Finset.mem_filter.mp hq).2
          rw [ghostCoeff_smul, ghostCoeff_ghostIntegralTopIdempotent]
          simp [hnot]
        exact (congrArg (· ∈ ((p.subgroup.relIndex p.stabilizer : K) * ·) '' (R₀ : Set K))
          ((Finset.sum_congr (by ext q; simp) fun _ _ ↦ rfl).trans hsum0)).mpr
          ⟨0, R₀.zero_mem, by simp⟩
    · have hemp : (Finset.univ.filter (fun q : Subcharacter G C ↦
          ∃ (h : p.subgroup ≤ q.subgroup),
            q.subgroup ≤ p.stabilizer ∧ q.hom.comp (Subgroup.inclusion h) = p.hom)).filter
          (fun q : Subcharacter G C ↦ q.subgroup = ⊤) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro q hq htop_q
        obtain ⟨_, hq_le, _⟩ := (Finset.mem_filter.mp hq).2
        exact hnorm (htop_q ▸ hq_le)
      have hsum0 :
          (∑ q ∈ Finset.univ.filter (fun q : Subcharacter G C ↦
              ∃ (h : p.subgroup ≤ q.subgroup),
                q.subgroup ≤ p.stabilizer ∧ q.hom.comp (Subgroup.inclusion h) = p.hom),
            ((IncidenceAlgebra.mu ℤ p.subgroup q.subgroup : ℤ) : K) *
              ghostCoeff ((t : K) • ghostIntegralTopIdempotent K G n g) q) = 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not _ (fun q : Subcharacter G C ↦ q.subgroup = ⊤),
          hemp, Finset.sum_empty, zero_add]
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hnot : q.subgroup ≠ ⊤ := (Finset.mem_filter.mp hq).2
        rw [ghostCoeff_smul, ghostCoeff_ghostIntegralTopIdempotent]
        simp [hnot]
      exact (congrArg (· ∈ ((p.subgroup.relIndex p.stabilizer : K) * ·) '' (R₀ : Set K))
        ((Finset.sum_congr (by ext q; simp) fun _ _ ↦ rfl).trans hsum0)).mpr
        ⟨0, R₀.zero_mem, by simp⟩

private lemma cyclicConductorRatio_top_dvd_iff (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] (g : G) (t : ℕ) :
    cyclicConductorRatio K G n ⊤ ⟨g, Subgroup.mem_top g⟩ ∣ t ↔
      let _ := Classical.decEq (Subgroup G)
      let _ : LocallyFiniteOrder (Subgroup G) :=
        @Fintype.toLocallyFiniteOrder (Subgroup G) _ (Fintype.ofFinite (Subgroup G))
          (fun _ _ ↦ Classical.propDecidable _) (fun _ _ ↦ Classical.propDecidable _)
      ∀ L : Subgroup G, L.Normal → g ∈ L ⊔ Subgroup.exponentResidual G n →
        (L.relIndex (Subgroup.normalizer (L : Set G)) : ℤ) ∣
          IncidenceAlgebra.mu ℤ L ⊤ *
            ((L ⊔ Subgroup.exponentResidual G n).index : ℤ) * (t : ℤ) := by
  let _ : Finite ↥(Subgroup.nTorsion Kˣ n) :=
    Subgroup.finite_nTorsion_units_of_hasEnoughRootsOfUnity K n
  let _ : Finite ↥(Subgroup.nTorsion ↥(Subgroup.nTorsion Kˣ n) (Monoid.exponent G)) :=
    Subtype.finite
  let _ := hasEnoughRootsOfUnity_nTorsion_units_exp K G n
  let C := ↥(Subgroup.nTorsion Kˣ n)
  let R₀ := (integralClosure ℤ K).toSubring
  rw [← mem_integralBurnsideSubring_top_iff K G n g (t : ℤ)]
  have hev_eq :
      cyclicDualPairEquivDualSubcharacter G K n
        ⟨⊤, QuotientGroup.mk' (Subgroup.exponentResidual (⊤ : Subgroup G) n)
          ⟨g, Subgroup.mem_top g⟩⟩ =
      ⟨⊤, evalTopHom K G n g⟩ := by
    refine DualSubcharacter.ext rfl fun ψ ψ' hψ ↦ ?_
    have hψ_eq : ψ' = ψ.comp (Subgroup.inclusion le_rfl) :=
      MonoidHom.ext fun ⟨x, hx⟩ ↦ (hψ x hx hx).symm
    subst hψ_eq
    rfl
  have hmark :
      ((t : ℤ) : K) • ghostIntegralTopIdempotent K G n g =
        markAlgHom K G C
          (((t * (Subgroup.exponentResidual G n).index : ℕ) : K) •
            cyclicPrimitiveIdempotent K G n ⊤ ⟨g, Subgroup.mem_top g⟩) := by
    have h0 := markAlgHom_index_exponentResidual_smul_primitiveIdempotent_top (K := K) n g
    dsimp only at h0
    rw [cyclicPrimitiveIdempotent_def]
    dsimp only
    rw [hev_eq, Nat.cast_mul, mul_smul, map_smul, h0, Int.cast_natCast]
  have hrange_iff :
      ((t : ℤ) : K) • ghostIntegralTopIdempotent K G n g ∈
          Set.range (fun a : integralBurnsideSubring R₀ G C ↦ markAlgHom K G C a.1) ↔
        (((t * (Subgroup.exponentResidual G n).index : ℕ) : K) •
          cyclicPrimitiveIdempotent K G n ⊤ ⟨g, Subgroup.mem_top g⟩) ∈
          integralBurnsideSubring R₀ G C := by
    rw [hmark]
    constructor
    · rintro ⟨a, ha⟩
      have ha_eq : a.1 = (((t * (Subgroup.exponentResidual G n).index : ℕ) : K) •
          cyclicPrimitiveIdempotent K G n ⊤ ⟨g, Subgroup.mem_top g⟩) :=
        markAlgHom_injective ha
      exact ha_eq ▸ a.2
    · intro hmem
      exact ⟨⟨_, hmem⟩, rfl⟩
  rw [hrange_iff]
  have hidx_pos : 0 < (Subgroup.exponentResidual G n).index := Subgroup.index_pos
  have hcond_mul :
      cyclicConductorRatio K G n ⊤ ⟨g, Subgroup.mem_top g⟩ *
          (Subgroup.exponentResidual G n).index =
        cyclicConductor K G n ⊤ ⟨g, Subgroup.mem_top g⟩ := by
    have hmul := cyclicConductorRatio_mul K G n ⊤ ⟨g, Subgroup.mem_top g⟩
    dsimp only at hmul
    rwa [relIndex_stabilizer_top_eq_index_exponentResidual] at hmul
  constructor
  · rintro ⟨k, hk⟩
    have hnat :
        (t * (Subgroup.exponentResidual G n).index : ℕ) =
          k * cyclicConductor K G n ⊤ ⟨g, Subgroup.mem_top g⟩ := by
      rw [hk, ← hcond_mul]; ring
    rw [hnat, Nat.cast_mul, mul_smul]
    exact smul_mem_integralBurnsideSubring (natCast_mem R₀ k) (cyclicConductor_smul_mem K G n _ _)
  · intro hmem
    have hdvdZ : (cyclicConductor K G n ⊤ ⟨g, Subgroup.mem_top g⟩ : ℤ) ∣
        ((t * (Subgroup.exponentResidual G n).index : ℕ) : ℤ) :=
      cyclicConductor_dvd_of_smul_mem K G n ⊤ ⟨g, Subgroup.mem_top g⟩ (by
        simpa only [Int.cast_natCast] using hmem)
    have hdvdN : cyclicConductor K G n ⊤ ⟨g, Subgroup.mem_top g⟩ ∣
        t * (Subgroup.exponentResidual G n).index := Int.natCast_dvd_natCast.mp hdvdZ
    rw [← hcond_mul] at hdvdN
    exact (Nat.mul_dvd_mul_iff_right hidx_pos).mp hdvdN

/-- Top-case `sInf` characterization of $r^{G,n}_{G,g}$: it is the smallest positive integer
$t$ such that $[N_G(L) : L] \mid \mu(L, G) [G : L G^{[n]}] t$ for every normal subgroup
$L \trianglelefteq G$ with $g \in L G^{[n]}$. -/
theorem cyclicConductorRatio_top_eq_sInf (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] (g : G) :
    let _ := Classical.decEq (Subgroup G)
    let _ := Fintype.ofFinite (Subgroup G)
    let _ : DecidableRel (α := Subgroup G) (· ≤ ·) := fun _ _ ↦ Classical.propDecidable _
    let _ : DecidableLT (Subgroup G) := fun _ _ ↦ Classical.propDecidable _
    let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
    cyclicConductorRatio K G n ⊤ ⟨g, Subgroup.mem_top g⟩ =
      sInf {t : ℕ | 0 < t ∧ ∀ L : Subgroup G, L.Normal →
        g ∈ L ⊔ Subgroup.exponentResidual G n →
        (L.relIndex (Subgroup.normalizer (L : Set G)) : ℤ) ∣
          IncidenceAlgebra.mu ℤ L ⊤ *
            ((L ⊔ Subgroup.exponentResidual G n).index : ℤ) * (t : ℤ)} := by
  let _ := Classical.decEq (Subgroup G)
  let _ : LocallyFiniteOrder (Subgroup G) :=
    @Fintype.toLocallyFiniteOrder (Subgroup G) _ (Fintype.ofFinite (Subgroup G))
      (fun _ _ ↦ Classical.propDecidable _) (fun _ _ ↦ Classical.propDecidable _)
  let r := cyclicConductorRatio K G n ⊤ ⟨g, Subgroup.mem_top g⟩
  let S : Set ℕ := {t : ℕ | 0 < t ∧ ∀ L : Subgroup G, L.Normal →
    g ∈ L ⊔ Subgroup.exponentResidual G n →
    (L.relIndex (Subgroup.normalizer (L : Set G)) : ℤ) ∣
      IncidenceAlgebra.mu ℤ L ⊤ *
        ((L ⊔ Subgroup.exponentResidual G n).index : ℤ) * (t : ℤ)}
  have hr_pos : 0 < r := cyclicConductorRatio_pos K G n ⊤ ⟨g, Subgroup.mem_top g⟩
  have hr_mem : r ∈ S :=
    ⟨hr_pos, (cyclicConductorRatio_top_dvd_iff K G n g r).mp dvd_rfl⟩
  have hs_mem := Nat.sInf_mem ⟨r, hr_mem⟩
  have hr_dvd_s : r ∣ sInf S := (cyclicConductorRatio_top_dvd_iff K G n g (sInf S)).mpr hs_mem.2
  exact le_antisymm (Nat.le_of_dvd hs_mem.1 hr_dvd_s) (Nat.sInf_le hr_mem)

end TopCharacterization

/-! ### 3. General Upper Bound $u^{G,n}_{H,h}$ and Coprime Equality -/

section UpperBound

/-- The upper bound $u^{G,n}_{H,h}$ (`\S 5`, Remark 5.8):
$$u^{G,n}_{H,h} := \mathrm{lcm}\left\{
  \frac{[K H^{[n]} : K H']_0}{([H : K H^{[n]}], [K H^{[n]} : K H'])_0} \;\middle|\;
  K \trianglelefteq H,\; h \in K H^{[n]}\right\}.$$ -/
@[expose] noncomputable def cyclicConductorRatioUpperBound (G : Type u) [Group G] [Finite G]
    (n : ℕ) (H : Subgroup G) (h : H) : ℕ :=
  let _ := Classical.decEq (Subgroup H)
  let _ := Fintype.ofFinite (Subgroup H)
  let _ : Finite H := Subtype.finite
  let _ := Classical.decPred fun K : Subgroup H ↦
    K.Normal ∧ h ∈ K ⊔ Subgroup.exponentResidual H n
  let S := Finset.univ.filter fun K : Subgroup H ↦
    K.Normal ∧ h ∈ K ⊔ Subgroup.exponentResidual H n
  S.lcm fun K ↦
    radical ((K ⊔ _root_.commutator H).relIndex (K ⊔ Subgroup.exponentResidual H n)) /
      radical (Nat.gcd (K ⊔ Subgroup.exponentResidual H n).index
        ((K ⊔ _root_.commutator H).relIndex (K ⊔ Subgroup.exponentResidual H n)))

/-- Unfolding lemma for `cyclicConductorRatioUpperBound`. -/
theorem cyclicConductorRatioUpperBound_def (G : Type u) [Group G] [Finite G]
    (n : ℕ) (H : Subgroup G) (h : H) :
    cyclicConductorRatioUpperBound G n H h =
      let _ := Classical.decEq (Subgroup H)
      let _ := Fintype.ofFinite (Subgroup H)
      let _ : Finite H := Subtype.finite
      let _ := Classical.decPred fun K : Subgroup H ↦
        K.Normal ∧ h ∈ K ⊔ Subgroup.exponentResidual H n
      let S := Finset.univ.filter fun K : Subgroup H ↦
        K.Normal ∧ h ∈ K ⊔ Subgroup.exponentResidual H n
      S.lcm fun K ↦
        radical ((K ⊔ _root_.commutator H).relIndex (K ⊔ Subgroup.exponentResidual H n)) /
          radical (Nat.gcd (K ⊔ Subgroup.exponentResidual H n).index
            ((K ⊔ _root_.commutator H).relIndex (K ⊔ Subgroup.exponentResidual H n))) :=
  rfl

private lemma relIndex_sup_exponentResidual_pos {G : Type u} [Group G] [Finite G]
    (n : ℕ) (H : Subgroup G) (K : Subgroup H) :
    0 < (K ⊔ _root_.commutator H).relIndex (K ⊔ Subgroup.exponentResidual H n) := by
  let _ : Finite H := Subtype.finite
  let _ : Finite (↥(K ⊔ Subgroup.exponentResidual H n)) := Subtype.finite
  let _ : Finite (↥(K ⊔ Subgroup.exponentResidual H n) ⧸
      (K ⊔ _root_.commutator H).subgroupOf (K ⊔ Subgroup.exponentResidual H n)) :=
    Quotient.finite _
  exact Nat.card_pos

/-- Positivity $0 < u^{G,n}_{H,h}$. -/
theorem cyclicConductorRatioUpperBound_pos (G : Type u) [Group G] [Finite G]
    (n : ℕ) (H : Subgroup G) (h : H) :
    0 < cyclicConductorRatioUpperBound G n H h := by
  classical
  let _ := Fintype.ofFinite (Subgroup H)
  let _ : Finite H := Subtype.finite
  rw [cyclicConductorRatioUpperBound_def]
  dsimp only
  refine Nat.pos_of_ne_zero ?_
  rw [Finset.lcm_ne_zero_iff]
  intro K _
  have hb_pos : 0 < (K ⊔ _root_.commutator H).relIndex (K ⊔ Subgroup.exponentResidual H n) :=
    relIndex_sup_exponentResidual_pos n H K
  have hdvd : radical (Nat.gcd (K ⊔ Subgroup.exponentResidual H n).index
        ((K ⊔ _root_.commutator H).relIndex (K ⊔ Subgroup.exponentResidual H n))) ∣
      radical ((K ⊔ _root_.commutator H).relIndex (K ⊔ Subgroup.exponentResidual H n)) :=
    radical_dvd_radical (Nat.gcd_dvd_right _ _) hb_pos.ne'
  have hle : radical (Nat.gcd (K ⊔ Subgroup.exponentResidual H n).index
        ((K ⊔ _root_.commutator H).relIndex (K ⊔ Subgroup.exponentResidual H n))) ≤
      radical ((K ⊔ _root_.commutator H).relIndex (K ⊔ Subgroup.exponentResidual H n)) :=
    Nat.le_of_dvd (Nat.radical_pos _) hdvd
  exact (Nat.div_pos hle (Nat.radical_pos _)).ne'

private lemma indAlgMap_mem_integralBurnsideSubring {K : Type*} {G : Type u} [Field K]
    [Group G] [Finite G] (n : ℕ) (H : Subgroup G) [Finite H]
    (y : FiberedBurnsideAlgebra K H ↥(Subgroup.nTorsion Kˣ n))
    (hy : y ∈ integralBurnsideSubring (integralClosure ℤ K).toSubring H
      ↥(Subgroup.nTorsion Kˣ n)) :
    indAlgMap K H y ∈ integralBurnsideSubring (integralClosure ℤ K).toSubring G
      ↥(Subgroup.nTorsion Kˣ n) := by
  let R₀ := (integralClosure ℤ K).toSubring
  rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis y, map_sum]
  refine sum_mem fun o _ ↦ ?_
  rw [map_smul]
  induction o using SubcharacterOrbit.ind with | h q =>
  rw [indAlgMap_basis]
  exact smul_mem_integralBurnsideSubring (hy _) (basis_mem_integralBurnsideSubring R₀ _)

/-- Induction divisibility: $r^{G,n}_{H,h} \mid r^{H,n}_{H,h}$. -/
theorem cyclicConductorRatio_dvd_top (K : Type*) (G : Type u) [Field K] [CharZero K]
    [Group G] [Finite G] (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (H : Subgroup G) (h : H) :
    let _ : Finite H := Subtype.finite
    cyclicConductorRatio K G n H h ∣
      cyclicConductorRatio K H n (⊤ : Subgroup H) ⟨h, Subgroup.mem_top h⟩ := by
  let _ : Finite H := Subtype.finite
  let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
  let r_H := cyclicConductorRatio K H n (⊤ : Subgroup H) ⟨h, Subgroup.mem_top h⟩
  have hmul_H : r_H * (Subgroup.exponentResidual H n).index =
      cyclicConductor K H n (⊤ : Subgroup H) ⟨h, Subgroup.mem_top h⟩ := by
    have hmul := cyclicConductorRatio_mul K H n (⊤ : Subgroup H) ⟨h, Subgroup.mem_top h⟩
    dsimp only at hmul
    rwa [relIndex_stabilizer_top_eq_index_exponentResidual] at hmul
  have hmem_H :
      ((r_H * (Subgroup.exponentResidual H n).index : ℕ) : K) •
        cyclicPrimitiveIdempotent K H n (⊤ : Subgroup H) ⟨h, Subgroup.mem_top h⟩ ∈
      integralBurnsideSubring (integralClosure ℤ K).toSubring H ↥(Subgroup.nTorsion Kˣ n) := by
    rw [hmul_H]
    exact cyclicConductor_smul_mem K H n (⊤ : Subgroup H) ⟨h, Subgroup.mem_top h⟩
  have hind := indAlgMap_mem_integralBurnsideSubring n H _ hmem_H
  rw [map_smul, indAlgMap_cyclicPrimitiveIdempotent K G n H h, smul_smul] at hind
  let rIdx := ((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer
  have hrel_mul :
      (Subgroup.exponentResidual H n).index * H.relIndex p.stabilizer = rIdx :=
    (relIndex_map_exponentResidual n H h).1
  have hcast :
      ((r_H * (Subgroup.exponentResidual H n).index : ℕ) : K) * (H.relIndex p.stabilizer : K) =
        ((r_H * rIdx : ℕ) : K) := by
    have hnat : r_H * (Subgroup.exponentResidual H n).index * H.relIndex p.stabilizer =
        r_H * rIdx := by
      rw [mul_assoc, hrel_mul]
    exact_mod_cast hnat
  rw [hcast] at hind
  have hdvdZ : (cyclicConductor K G n H h : ℤ) ∣ ((r_H * rIdx : ℕ) : ℤ) :=
    cyclicConductor_dvd_of_smul_mem K G n H h (by simpa only [Int.cast_natCast] using hind)
  have hdvdN : cyclicConductor K G n H h ∣ r_H * rIdx := Int.natCast_dvd_natCast.mp hdvdZ
  have hmul_G : cyclicConductorRatio K G n H h * rIdx = cyclicConductor K G n H h :=
    cyclicConductorRatio_mul K G n H h
  rw [← hmul_G] at hdvdN
  exact (Nat.mul_dvd_mul_iff_right (relIndex_map_exponentResidual_pos n H h)).mp hdvdN

/-- Upper bound divisibility in the top group: $r^{H,n}_{H,h} \mid u^{G,n}_{H,h}$. -/
theorem cyclicConductorRatio_top_dvd_upperBound (K : Type*) (G : Type u)
    [Field K] [CharZero K] [Group G] [Finite G] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity K n] (H : Subgroup G) (h : H) :
    let _ : Finite H := Subtype.finite
    cyclicConductorRatio K H n (⊤ : Subgroup H) ⟨h, Subgroup.mem_top h⟩ ∣
      cyclicConductorRatioUpperBound G n H h := by
  classical
  let _ : Finite H := Subtype.finite
  let _ := Classical.decEq (Subgroup H)
  let _ := Fintype.ofFinite (Subgroup H)
  let _ : LocallyFiniteOrder (Subgroup H) :=
    @Fintype.toLocallyFiniteOrder (Subgroup H) _ (Fintype.ofFinite (Subgroup H))
      (fun _ _ ↦ Classical.propDecidable _) (fun _ _ ↦ Classical.propDecidable _)
  rw [cyclicConductorRatio_top_dvd_iff]
  dsimp only
  intro L hL_norm hh_mem
  let f : Subgroup H → ℕ := fun M ↦
    radical ((M ⊔ _root_.commutator H).relIndex (M ⊔ Subgroup.exponentResidual H n)) /
      radical (Nat.gcd (M ⊔ Subgroup.exponentResidual H n).index
        ((M ⊔ _root_.commutator H).relIndex (M ⊔ Subgroup.exponentResidual H n)))
  have hf_dvd : f L ∣ cyclicConductorRatioUpperBound G n H h := by
    let _ := Classical.decPred fun K : Subgroup H ↦
      K.Normal ∧ h ∈ K ⊔ Subgroup.exponentResidual H n
    rw [cyclicConductorRatioUpperBound_def]
    dsimp only
    exact Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_norm, hh_mem⟩)
  let a := (L ⊔ Subgroup.exponentResidual H n).index
  let b := (L ⊔ _root_.commutator H).relIndex (L ⊔ Subgroup.exponentResidual H n)
  have ha_ne : a ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hb_ne : b ≠ 0 := (relIndex_sup_exponentResidual_pos n H L).ne'
  have hsup_le : L ⊔ _root_.commutator H ≤ L ⊔ Subgroup.exponentResidual H n :=
    sup_le_sup_left (Subgroup.commutator_le_exponentResidual H n) L
  have hidx_mul : (L ⊔ _root_.commutator H).index = a * b := by
    simpa [a, b, mul_comm] using (Subgroup.relIndex_mul_index hsup_le).symm
  have hrad_dvd : radical ((L ⊔ _root_.commutator H).index) ∣
      a * cyclicConductorRatioUpperBound G n H h := by
    rw [hidx_mul]
    exact (Nat.radical_mul_dvd_mul_div_radical ha_ne hb_ne).trans (Nat.mul_dvd_mul_left a hf_dvd)
  have hdvd_hio := hawkesIsaacsOzaydin_thm45 L
  have hrad_dvdZ : (radical ((L ⊔ _root_.commutator H).index) : ℤ) ∣
      ((L ⊔ Subgroup.exponentResidual H n).index : ℤ) *
        (cyclicConductorRatioUpperBound G n H h : ℤ) := by
    exact_mod_cast hrad_dvd
  exact hdvd_hio.trans ((mul_dvd_mul_left _ hrad_dvdZ).trans (by rw [mul_assoc]))

/-- Upper bound divisibility: $r^{G,n}_{H,h} \mid u^{G,n}_{H,h}$. -/
theorem cyclicConductorRatio_dvd_upperBound (K : Type*) (G : Type u)
    [Field K] [CharZero K] [Group G] [Finite G] (n : ℕ) [NeZero n]
    [HasEnoughRootsOfUnity K n] (H : Subgroup G) (h : H) :
    cyclicConductorRatio K G n H h ∣ cyclicConductorRatioUpperBound G n H h :=
  (cyclicConductorRatio_dvd_top K G n H h).trans
    (cyclicConductorRatio_top_dvd_upperBound K G n H h)

private lemma relIndex_sup_commutator_dvd {G : Type u} [Group G] [Finite G]
    (n : ℕ) (H : Subgroup G) (K : Subgroup H) :
    (K ⊔ _root_.commutator H).relIndex (K ⊔ Subgroup.exponentResidual H n) ∣
      (_root_.commutator H).relIndex (Subgroup.exponentResidual H n) := by
  let _ : Finite H := Subtype.finite
  have hnorm : (K ⊔ _root_.commutator H).Normal := ⟨fun y hy x ↦ by
    have hcomm : ⁅x, y⁆ ∈ _root_.commutator H :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    have hxy : x * y * x⁻¹ = ⁅x, y⁆ * y := by rw [commutatorElement_def]; group
    rw [hxy]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hcomm) hy⟩
  let π : ↥(Subgroup.exponentResidual H n) →*
      ↥(K ⊔ Subgroup.exponentResidual H n) ⧸
        (K ⊔ _root_.commutator H).subgroupOf (K ⊔ Subgroup.exponentResidual H n) :=
    (QuotientGroup.mk' _).comp (Subgroup.inclusion le_sup_right)
  have hsurj : Function.Surjective π := by
    intro q
    induction q using QuotientGroup.induction_on with | H x =>
    rcases x with ⟨x, hx⟩
    rcases (Subgroup.mem_sup_of_normal_right).mp hx with ⟨k, hk, r, hr, rfl⟩
    refine ⟨⟨r, hr⟩, QuotientGroup.eq.mpr ?_⟩
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
    have hcomm : ⁅k⁻¹, r⁻¹⁆ ∈ _root_.commutator H :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top k⁻¹) (Subgroup.mem_top r⁻¹)
    rw [commutatorElement_def, inv_inv, inv_inv] at hcomm
    change r⁻¹ * (k * r) ∈ K ⊔ _root_.commutator H
    have hkr : r⁻¹ * (k * r) = k * (k⁻¹ * r⁻¹ * k * r) := by group
    rw [hkr]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hk) (Subgroup.mem_sup_right hcomm)
  have hker_le : (_root_.commutator H).subgroupOf (Subgroup.exponentResidual H n) ≤ π.ker := by
    rintro ⟨r, _⟩ hcomm
    simp only [π, MonoidHom.comp_apply, MonoidHom.mem_ker, Subgroup.coe_inclusion,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact Subgroup.mem_sup_right (Subgroup.mem_subgroupOf.mp hcomm)
  change Nat.card (↥(K ⊔ Subgroup.exponentResidual H n) ⧸
      (K ⊔ _root_.commutator H).subgroupOf (K ⊔ Subgroup.exponentResidual H n)) ∣
    Nat.card (↥(Subgroup.exponentResidual H n) ⧸
      (_root_.commutator H).subgroupOf (Subgroup.exponentResidual H n))
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hsurj).toEquiv,
    ← Subgroup.index_eq_card, ← Subgroup.index_eq_card]
  exact Subgroup.index_dvd_of_le hker_le

/-- Divisibility by the global radical: $u^{G,n}_{H,h} \mid [H^{[n]} : H']_0$. -/
theorem upperBound_dvd_radical (G : Type u) [Group G] [Finite G]
    (n : ℕ) (H : Subgroup G) (h : H) :
    cyclicConductorRatioUpperBound G n H h ∣
      radical ((_root_.commutator H).relIndex (Subgroup.exponentResidual H n)) := by
  classical
  let _ : Finite H := Subtype.finite
  let _ := Fintype.ofFinite (Subgroup H)
  rw [cyclicConductorRatioUpperBound_def]
  dsimp only
  refine Finset.lcm_dvd fun K _ ↦ ?_
  have hb_pos : 0 < (K ⊔ _root_.commutator H).relIndex (K ⊔ Subgroup.exponentResidual H n) :=
    relIndex_sup_exponentResidual_pos n H K
  have hgcd_dvd : radical (Nat.gcd (K ⊔ Subgroup.exponentResidual H n).index
        ((K ⊔ _root_.commutator H).relIndex (K ⊔ Subgroup.exponentResidual H n))) ∣
      radical ((K ⊔ _root_.commutator H).relIndex (K ⊔ Subgroup.exponentResidual H n)) :=
    radical_dvd_radical (Nat.gcd_dvd_right _ _) hb_pos.ne'
  have hrel_ne : (_root_.commutator H).relIndex (Subgroup.exponentResidual H n) ≠ 0 := by
    let _ : Finite ↥(Subgroup.exponentResidual H n) := Subtype.finite
    let _ : Finite (↥(Subgroup.exponentResidual H n) ⧸
        (_root_.commutator H).subgroupOf (Subgroup.exponentResidual H n)) := Quotient.finite _
    exact Subgroup.index_ne_zero_of_finite
  have hrad_dvd := radical_dvd_radical (relIndex_sup_commutator_dvd n H K) hrel_ne
  exact (Nat.div_dvd_of_dvd hgcd_dvd).trans hrad_dvd

/-- Coprime splitting for intermediate subgroups: when $n \mid \mathrm{exp}(G)$ with
$(n, \mathrm{exp}(G)/n) = 1$, for every subgroup $K \le H$,
$[H : K H^{[n]}]$ and $[K H^{[n]} : K H']$ are coprime. -/
theorem coprime_index_sup_exponentResidual_relIndex {G : Type u} [Group G] [Finite G]
    {n : ℕ} (hn : n ∣ Monoid.exponent G) (hcop : n.Coprime (Monoid.exponent G / n))
    (H : Subgroup G) (K : Subgroup H) :
    ((K ⊔ Subgroup.exponentResidual H n).index).Coprime
      ((K ⊔ _root_.commutator H).relIndex (K ⊔ Subgroup.exponentResidual H n)) := by
  have hcop_H := Subgroup.coprime_index_exponentResidual_relIndex_commutator_of_le H hn hcop
  have h1 : (K ⊔ Subgroup.exponentResidual H n).index ∣ (Subgroup.exponentResidual H n).index :=
    Subgroup.index_dvd_of_le le_sup_right
  have h2 : (K ⊔ _root_.commutator H).relIndex (K ⊔ Subgroup.exponentResidual H n) ∣
      (_root_.commutator H).relIndex (Subgroup.exponentResidual H n) :=
    relIndex_sup_commutator_dvd n H K
  exact (hcop_H.coprime_dvd_left h1).coprime_dvd_right h2

/-- Under the coprime splitting hypothesis $n \mid \mathrm{exp}(G)$ and
$(n, \mathrm{exp}(G)/n) = 1$,
$$u^{G,n}_{H,h} = [H^{[n]} : H']_0 = r^{G,n}_{H,h}.$$ -/
theorem cyclicConductorRatioUpperBound_eq_radical_of_coprime (K : Type*) (G : Type u)
    [Field K] [CharZero K] [Group G] [Finite G] {n : ℕ} [NeZero n]
    [HasEnoughRootsOfUnity K n] (hn : n ∣ Monoid.exponent G)
    (hcop : n.Coprime (Monoid.exponent G / n)) (H : Subgroup G) (h : H) :
    cyclicConductorRatioUpperBound G n H h =
      radical ((_root_.commutator H).relIndex (Subgroup.exponentResidual H n)) ∧
    radical ((_root_.commutator H).relIndex (Subgroup.exponentResidual H n)) =
      cyclicConductorRatio K G n H h := by
  let p : CyclicDualPair G n := ⟨H, QuotientGroup.mk' (Subgroup.exponentResidual H n) h⟩
  let rIdx := ((Subgroup.exponentResidual H n).map H.subtype).relIndex p.stabilizer
  let rad := radical ((_root_.commutator H).relIndex (Subgroup.exponentResidual H n))
  have hr_pos : 0 < rIdx := relIndex_map_exponentResidual_pos n H h
  have hlow := index_mul_radical_dvd_cyclicConductor K G hn hcop H h
  dsimp only at hlow
  have hmul_G : cyclicConductorRatio K G n H h * rIdx = cyclicConductor K G n H h :=
    cyclicConductorRatio_mul K G n H h
  rw [← hmul_G, mul_comm rIdx] at hlow
  have hrad_dvd_r : rad ∣ cyclicConductorRatio K G n H h :=
    (Nat.mul_dvd_mul_iff_right hr_pos).mp hlow
  have hr_dvd_u : cyclicConductorRatio K G n H h ∣ cyclicConductorRatioUpperBound G n H h :=
    cyclicConductorRatio_dvd_upperBound K G n H h
  have hu_dvd_rad : cyclicConductorRatioUpperBound G n H h ∣ rad :=
    upperBound_dvd_radical G n H h
  exact ⟨Nat.dvd_antisymm hu_dvd_rad (hrad_dvd_r.trans hr_dvd_u),
    Nat.dvd_antisymm hrad_dvd_r (hr_dvd_u.trans hu_dvd_rad)⟩

end UpperBound

end Papers.arxiv_2406_14513
