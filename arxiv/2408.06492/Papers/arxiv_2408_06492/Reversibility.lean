module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A random walk on the category
   of finite abelian $p$-groups", arXiv:2408.06492v1, https://arxiv.org/abs/2408.06492v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06492.BipartiteWalk
public import Papers.arxiv_2408_06492.Defs
public import Papers.arxiv_2408_06492.Extensions
public import Papers.arxiv_2408_06492.Operators
public import Papers.arxiv_2408_06492.PadicAutOrbits
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Detailed Balance, Orbit Bijection, Normalization, and Weighted Bipartite Graph

Orbit-stabilizer identities on `ExtClass` and `GroupK`, the $\mathbb{Z}_p$ orbit measure example,
exact-sequence reversibility, the canonical orbit bijection between extension orbits and cokernel
orbits, exact-sequence measures, detailed balance `μ₀(G) d^{*k}(G, H) = μ_k(H) d^k(H, G)`,
normalization of `d^k`, `μ_k`, and `Δ₀^k`, and the weighted bipartite graph realization from
Sections 1.2 and 2.1–2.5 of Nikita Lvov, *A Random Walk on the Category of Finite Abelian
$p$-groups* (`arXiv:2408.06492v1`), proved under standard Lean axioms.

## Main declarations

* **Orbit-stabilizer formulas and $\mathbb{Z}_p$ example**:
  `Papers.arxiv_2408_06492.prob_autOrbit_extClass`,
  `Papers.arxiv_2408_06492.mu0_mul_prob_autOrbit_extClass`,
  `Papers.arxiv_2408_06492.muk_mul_haarProb_autOrbit_groupK`,
  `Papers.arxiv_2408_06492.haarProb_autOrbit_padicInt_example`,
  `Papers.arxiv_2408_06492.kauxiliarygeneralselfadjtheorem`,
  `Papers.arxiv_2408_06492.auxiliarygeneralselfadjtheorem`.
* **Orbit bijection, exact-sequence measures, detailed balance, and normalization**:
  `Papers.arxiv_2408_06492.extOrbitEquivInjOrbit`,
  `Papers.arxiv_2408_06492.exactSeqExtMeasure`,
  `Papers.arxiv_2408_06492.exactSeqQuotMeasure`,
  `Papers.arxiv_2408_06492.thm_exactseq_measure`,
  `Papers.arxiv_2408_06492.thm_exactseq_measure_one`,
  `Papers.arxiv_2408_06492.kgeneralselfadjtheorem`,
  `Papers.arxiv_2408_06492.generalselfadjtheorem`,
  `Papers.arxiv_2408_06492.hasSum_probDk_one`,
  `Papers.arxiv_2408_06492.hasSum_muk_one`,
  `Papers.arxiv_2408_06492.probDelta0K_reversible`,
  `Papers.arxiv_2408_06492.hasSum_probDelta0K_one`,
  `Papers.arxiv_2408_06492.probDelta0K_le_one`,
  `Papers.arxiv_2408_06492.probDelta0_le_one`.
* **Weighted bipartite graph**:
  `Papers.arxiv_2408_06492.bipartiteSumReversible_dk_dkStar`,
  `Papers.arxiv_2408_06492.bipartiteSumReversible_d_dStar`,
  `Papers.arxiv_2408_06492.bipartiteEdgeWeight_eq_sum_orbits`.

## Source correspondence

Corresponds to `arXiv:2408.06492v1`:
* `\label{philemma}`, `\label{thm:gmeasure}` — `prob_autOrbit_extClass`,
  `mu0_mul_prob_autOrbit_extClass`.
* `\label{eqn:hlemma}`, Example (Section 1.2) —
  `muk_mul_haarProb_autOrbit_groupK`, `haarProb_autOrbit_padicInt_example`.
* `\label{thm:exactseq}`,
  `\label{kauxiliarygeneralselfadjtheorem}` — `kauxiliarygeneralselfadjtheorem`,
  `auxiliarygeneralselfadjtheorem`, `thm_exactseq_measure`, `thm_exactseq_measure_one`.
* `\label{generalselfadjtheorem}`, `\label{cor:weightedgraph}` —
  `kgeneralselfadjtheorem`, `generalselfadjtheorem`, `bipartiteSumReversible_dk_dkStar`,
  `bipartiteSumReversible_d_dStar`, `bipartiteEdgeWeight_eq_sum_orbits`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_06492

open Filter Function Matrix MeasureTheory PaperLib Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Orbit-Stabilizer on `ExtClass` and Haar Orbit Product with `muk` -/

section OrbitStabilizer

private lemma natCard_autGroup0_pos {p : ℕ} [Fact p.Prime] (G : X0 p) :
    0 < Nat.card (Group0 G ≃+ Group0 G) :=
  AddCommGroup.natCard_addAut_pos (Group0 G)

private lemma natCard_group0_pos {p : ℕ} [Fact p.Prime] (G : X0 p) :
    0 < Nat.card (Group0 G) := by
  rw [natCard_group0 Fact.out G]
  exact pow_pos (Fact.out : p.Prime).pos _

private lemma finite_padicAut_group0 {p : ℕ} [Fact p.Prime] (G : X0 p) :
    Finite (Group0 G ≃ₗ[ℤ_[p]] Group0 G) :=
  have : Finite (Group0 G ≃+ Group0 G) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  Finite.of_equiv _ (padicLinearEquivEquivAddEquiv (isAddPGroup_group0 G)).symm

private lemma natCard_padicAut_group0 {p : ℕ} [Fact p.Prime] (G : X0 p) :
    Nat.card (Group0 G ≃ₗ[ℤ_[p]] Group0 G) = Nat.card (Group0 G ≃+ Group0 G) :=
  Nat.card_congr (padicLinearEquivEquivAddEquiv (isAddPGroup_group0 G))

private lemma natCard_orbit_mul_stabilizer_extClass {p k : ℕ} [Fact p.Prime] (G : X0 p)
    (c : ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)) :
    Nat.card (MulAction.orbit (Group0 G ≃ₗ[ℤ_[p]] Group0 G) c) *
        Nat.card (MulAction.stabilizer (Group0 G ≃ₗ[ℤ_[p]] Group0 G) c) =
      Nat.card (Group0 G ≃+ Group0 G) := by
  classical
  have : Finite (Group0 G ≃ₗ[ℤ_[p]] Group0 G) := finite_padicAut_group0 G
  let _ : Fintype (Group0 G ≃ₗ[ℤ_[p]] Group0 G) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbit (Group0 G ≃ₗ[ℤ_[p]] Group0 G) c) := Fintype.ofFinite _
  let _ : Fintype (MulAction.stabilizer (Group0 G ≃ₗ[ℤ_[p]] Group0 G) c) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Group0 G ≃ₗ[ℤ_[p]] Group0 G) c,
    ← Nat.card_eq_fintype_card, natCard_padicAut_group0 G]

/-- Orbit-Stabilizer Lemma on `ExtClass` (`\label{philemma}`, L2876): for $G \in X_0$ and
$c \in \mathrm{Ext}^1_{\mathbb{Z}_p}(G, \mathbb{Z}_p^k)$, the uniform probability of the
$\mathrm{Aut}(G)$-orbit of $c$ equals
$|\mathrm{Aut}(G)| / (|\mathrm{Aut}(G, c)| |G|^k)$. -/
theorem prob_autOrbit_extClass {p k : ℕ} [Fact p.Prime] (G : X0 p)
    (c : ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)) :
    (Nat.card (MulAction.orbit (Group0 G ≃ₗ[ℤ_[p]] Group0 G) c) : ℝ) /
        (Nat.card (ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)) : ℝ) =
      (Nat.card (Group0 G ≃+ Group0 G) : ℝ) /
        ((Nat.card (MulAction.stabilizer (Group0 G ≃ₗ[ℤ_[p]] Group0 G) c) : ℝ) *
          (Nat.card (Group0 G) : ℝ) ^ k) := by
  have hmul := natCard_orbit_mul_stabilizer_extClass G c
  have hstab0 : (Nat.card (MulAction.stabilizer (Group0 G ≃ₗ[ℤ_[p]] Group0 G) c) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (right_ne_zero_of_mul (hmul.symm ▸ (natCard_autGroup0_pos G).ne'))
  have horb : (Nat.card (MulAction.orbit (Group0 G ≃ₗ[ℤ_[p]] Group0 G) c) : ℝ) =
      (Nat.card (Group0 G ≃+ Group0 G) : ℝ) /
        (Nat.card (MulAction.stabilizer (Group0 G ≃ₗ[ℤ_[p]] Group0 G) c) : ℝ) :=
    eq_div_of_mul_eq hstab0 (by exact_mod_cast hmul)
  rw [natCard_extClass_padic_pi G, Nat.cast_pow, horb, div_div]

/-- Orbit-Stabilizer Lemma for the extension class of a short exact sequence
`S : ShortExactExt ℤ_[p] (Fin k → ℤ_[p]) E (Group0 G)`. -/
theorem prob_autOrbit_extClass_shortExact {p k : ℕ} [Fact p.Prime] {G : X0 p} {E : Type*}
    [AddCommGroup E] [Module ℤ_[p] E] (S : ShortExactExt ℤ_[p] (Fin k → ℤ_[p]) E (Group0 G)) :
    (Nat.card (MulAction.orbit (Group0 G ≃ₗ[ℤ_[p]] Group0 G) S.extClass) : ℝ) /
        (Nat.card (ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)) : ℝ) =
      (Nat.card (Group0 G ≃+ Group0 G) : ℝ) /
        ((Nat.card (AutFixExt S) : ℝ) * (Nat.card (Group0 G) : ℝ) ^ k) := by
  rw [autFixExt_def]; exact prob_autOrbit_extClass G S.extClass

/-- Rank-$1$ specialization of `prob_autOrbit_extClass` (`\label{philemma}`, L2302). -/
theorem prob_autOrbit_extClass_one {p : ℕ} [Fact p.Prime] (G : X0 p)
    (c : ExtClass ℤ_[p] (Fin 1 → ℤ_[p]) (Group0 G)) :
    (Nat.card (MulAction.orbit (Group0 G ≃ₗ[ℤ_[p]] Group0 G) c) : ℝ) /
        (Nat.card (ExtClass ℤ_[p] (Fin 1 → ℤ_[p]) (Group0 G)) : ℝ) =
      (Nat.card (Group0 G ≃+ Group0 G) : ℝ) /
        ((Nat.card (MulAction.stabilizer (Group0 G ≃ₗ[ℤ_[p]] Group0 G) c) : ℝ) *
          (Nat.card (Group0 G) : ℝ)) := by
  simpa only [pow_one] using prob_autOrbit_extClass G c

/-- Weighted `ExtClass` orbit identity (`\label{eqn:philemma}`, L2334 & `thm:gmeasure`, L1841):
$\mu_0(G) \cdot \mathbb{P}(\mathrm{Aut}(G) \circ c) =
\frac{c_0}{|\mathrm{Aut}(G, c)| |G|^k}$. -/
theorem mu0_mul_prob_autOrbit_extClass {p k : ℕ} [Fact p.Prime] (G : X0 p)
    (c : ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)) :
    mu0 p G * ((Nat.card (MulAction.orbit (Group0 G ≃ₗ[ℤ_[p]] Group0 G) c) : ℝ) /
        (Nat.card (ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)) : ℝ)) =
      c0 p / ((Nat.card (MulAction.stabilizer (Group0 G ≃ₗ[ℤ_[p]] Group0 G) c) : ℝ) *
        (Nat.card (Group0 G) : ℝ) ^ k) := by
  rw [prob_autOrbit_extClass G c, mu0_apply]
  have haut0 : (Nat.card (Group0 G ≃+ Group0 G) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (natCard_autGroup0_pos G).ne'
  have hmul := natCard_orbit_mul_stabilizer_extClass G c
  have hstab0 : (Nat.card (MulAction.stabilizer (Group0 G ≃ₗ[ℤ_[p]] Group0 G) c) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (right_ne_zero_of_mul (hmul.symm ▸ (natCard_autGroup0_pos G).ne'))
  have hG0 : (Nat.card (Group0 G) : ℝ) ^ k ≠ 0 :=
    pow_ne_zero k (Nat.cast_ne_zero.mpr (natCard_group0_pos G).ne')
  field_simp [haut0, hstab0, hG0]

/-- Weighted `ExtClass` orbit identity for a short exact sequence `S`,
equating $\mu_0(G) \mathbb{P}(\mathrm{Aut}(G) \circ S)$ with
$c_0 / (|\mathrm{Aut}(G, S)| |G|^k)$, $c_0 / (|\mathrm{Aut}(E, \mathrm{inj})| |E /
\mathrm{im}|^k)$, and $c_0 / (|\mathrm{Aut}(S)| |G|^k)$. -/
theorem mu0_mul_prob_autOrbit_extClass_shortExact {p k : ℕ} [Fact p.Prime] {G : X0 p}
    {E : Type*} [AddCommGroup E] [Module ℤ_[p] E]
    (S : ShortExactExt ℤ_[p] (Fin k → ℤ_[p]) E (Group0 G)) :
    mu0 p G * ((Nat.card (MulAction.orbit (Group0 G ≃ₗ[ℤ_[p]] Group0 G) S.extClass) : ℝ) /
        (Nat.card (ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)) : ℝ)) =
      c0 p / ((Nat.card (AutFixExt S) : ℝ) * (Nat.card (Group0 G) : ℝ) ^ k) ∧
      c0 p / ((Nat.card (AutFixExt S) : ℝ) * (Nat.card (Group0 G) : ℝ) ^ k) =
        c0 p / ((Nat.card (ShortExactAuto S) : ℝ) * (Nat.card (Group0 G) : ℝ) ^ k) ∧
      c0 p / ((Nat.card (ShortExactAuto S) : ℝ) * (Nat.card (Group0 G) : ℝ) ^ k) =
        c0 p / ((Nat.card (AutFixInj S) : ℝ) *
          (Nat.card (E ⧸ LinearMap.range S.inj) : ℝ) ^ k) := by
  have hAut1 : Nat.card (AutFixExt S) = Nat.card (ShortExactAuto S) :=
    (Nat.card_congr (shortExactAutoMulEquivAutFixExt (isAddPGroup_group0 G) S).toEquiv).symm
  have hAut2 : Nat.card (ShortExactAuto S) = Nat.card (AutFixInj S) :=
    (Nat.card_congr (autFixInjMulEquivShortExactAuto S).toEquiv).symm
  have hQ : Nat.card (Group0 G) = Nat.card (E ⧸ LinearMap.range S.inj) :=
    (Nat.card_congr S.quotRangeInjLinearEquiv.toEquiv).symm
  exact ⟨by rw [autFixExt_def]; exact mu0_mul_prob_autOrbit_extClass G S.extClass,
    by rw [hAut1], by rw [hAut2, hQ]⟩

/-- Rank-$1$ weighted `ExtClass` orbit identity (`\label{eqn:philemma}`, L2334). -/
theorem mu0_mul_prob_autOrbit_extClass_one {p : ℕ} [Fact p.Prime] (G : X0 p)
    (c : ExtClass ℤ_[p] (Fin 1 → ℤ_[p]) (Group0 G)) :
    mu0 p G * ((Nat.card (MulAction.orbit (Group0 G ≃ₗ[ℤ_[p]] Group0 G) c) : ℝ) /
        (Nat.card (ExtClass ℤ_[p] (Fin 1 → ℤ_[p]) (Group0 G)) : ℝ)) =
      c0 p / ((Nat.card (MulAction.stabilizer (Group0 G ≃ₗ[ℤ_[p]] Group0 G) c) : ℝ) *
        (Nat.card (Group0 G) : ℝ)) := by
  simpa only [pow_one] using mu0_mul_prob_autOrbit_extClass G c

/-- Weighted Haar orbit product (`\label{eqn:hlemma}`, L2388 & `thm:hmeasure`, L1866):
$\mu_k(H) \cdot \nu(\mathrm{Aut}(H) \circ h) =
\frac{c_0}{|\mathrm{Aut}(H, h)| |H / \mathrm{im}(h)|^k}$. -/
theorem muk_mul_haarProb_autOrbit_groupK {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    {h : Fin k → GroupK H} (hFin : Finite (GroupK H ⧸ cokerPiSubmodule p k h)) :
    muk p k H * (haarProb (Fin k → GroupK H)).real
        {g | ∃ α : GroupK H ≃ₗ[ℤ_[p]] GroupK H, g = fun i ↦ α (h i)} =
      c0 p / ((Nat.card (AutFixInj (cokerPiShortExact H h hFin)) : ℝ) *
        (Nat.card (GroupK H ⧸ cokerPiSubmodule p k h) : ℝ) ^ k) := by
  rw [haarProb_autOrbit_groupK H hFin, muk_apply]
  have hck0 : ck p k ≠ 0 := (ck_pos Fact.out k).ne'
  have hT0 : (Nat.card (Group0 H.tors) : ℝ) ^ k ≠ 0 :=
    pow_ne_zero k (Nat.cast_ne_zero.mpr (natCard_group0_pos H.tors).ne')
  have hAut0 : (Nat.card (Group0 H.tors ≃+ Group0 H.tors) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (natCard_autGroup0_pos H.tors).ne'
  field_simp [hck0, hT0, hAut0]

/-- Rank-$1$ weighted Haar orbit product (`\label{eqn:hlemma}`, L2388). -/
theorem muk_mul_haarProb_autOrbit_groupK_one {p : ℕ} [Fact p.Prime] (H : Xk p 1)
    {h : Fin 1 → GroupK H} (hFin : Finite (GroupK H ⧸ cokerPiSubmodule p 1 h)) :
    muk p 1 H * (haarProb (Fin 1 → GroupK H)).real
        {g | ∃ α : GroupK H ≃ₗ[ℤ_[p]] GroupK H, g = fun i ↦ α (h i)} =
      c0 p / ((Nat.card (AutFixInj (cokerPiShortExact H h hFin)) : ℝ) *
        (Nat.card (GroupK H ⧸ cokerPiSubmodule p 1 h) : ℝ)) := by
  simpa only [pow_one] using muk_mul_haarProb_autOrbit_groupK H hFin

/-- Example for $H \cong \mathbb{Z}_p$ (`RandomWalkOnGroups.tex`, Section 1.2): for
$H = \langle 0 \rangle \in X_1$ (trivial torsion, so $\mathrm{GroupK}\,H \cong \mathbb{Z}_p$) and
$h \in (\mathrm{GroupK}\,H)^1$ with finite cokernel, $\mathrm{Aut}(H) \circ h$ consists of all
elements with the same $p$-adic unit class as $h$, and its Haar probability equals
$\frac{p - 1}{p} \cdot \frac{1}{|H / \mathrm{im}(h)|}$. -/
theorem haarProb_autOrbit_padicInt_example {p : ℕ} [Fact p.Prime]
    (h : Fin 1 → GroupK (⟨default⟩ : Xk p 1))
    (hFin : Finite (GroupK (⟨default⟩ : Xk p 1) ⧸ cokerPiSubmodule p 1 h)) :
    let H : Xk p 1 := ⟨default⟩
    {g : Fin 1 → GroupK H | ∃ α : GroupK H ≃ₗ[ℤ_[p]] GroupK H, g = fun i ↦ α (h i)} =
        {g | ∃ u : ℤ_[p]ˣ, (g 0).2 0 = (u : ℤ_[p]) * (h 0).2 0} ∧
      (haarProb (Fin 1 → GroupK H)).real
          {g | ∃ α : GroupK H ≃ₗ[ℤ_[p]] GroupK H, g = fun i ↦ α (h i)} =
        (((p : ℝ) - 1) / p) / (Nat.card (GroupK H ⧸ cokerPiSubmodule p 1 h) : ℝ) := by
  dsimp only
  let H : Xk p 1 := ⟨default⟩
  have hTcard : Nat.card (Group0 H.tors) = 1 := by
    rw [natCard_group0 Fact.out H.tors]; exact pow_zero p
  have hTsub : Subsingleton (Group0 H.tors) := (Nat.card_eq_one_iff_unique.mp hTcard).1
  have hAutTcard : Nat.card (Group0 H.tors ≃+ Group0 H.tors) = 1 :=
    Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun _ _ ↦ AddEquiv.ext fun _ ↦ hTsub.elim _ _⟩, ⟨AddEquiv.refl _⟩⟩
  let e1 : GroupK H := (0, fun _ ↦ 1)
  have hdecomp : ∀ x : GroupK H, x = (x.2 0) • e1 := fun x ↦
    Prod.ext (hTsub.elim _ _) (funext fun i ↦ by fin_cases i; simp [e1])
  have hα_mul : ∀ (α : GroupK H ≃ₗ[ℤ_[p]] GroupK H) (x : GroupK H),
      (α x).2 0 = (α e1).2 0 * x.2 0 := fun α x ↦ by
    conv_lhs => rw [hdecomp x, map_smul]
    simp [mul_comm]
  have hset : {g : Fin 1 → GroupK H |
        ∃ α : GroupK H ≃ₗ[ℤ_[p]] GroupK H, g = fun i ↦ α (h i)} =
      {g | ∃ u : ℤ_[p]ˣ, (g 0).2 0 = (u : ℤ_[p]) * (h 0).2 0} := by
    ext g; simp only [mem_ofPred_eq]; constructor
    · rintro ⟨α, rfl⟩
      have hlr : (α e1).2 0 * (α.symm e1).2 0 = 1 := by
        have h1 := hα_mul α (α.symm e1); rw [α.apply_symm_apply] at h1; exact h1.symm
      refine ⟨⟨(α e1).2 0, (α.symm e1).2 0, hlr, (mul_comm ((α.symm e1).2 0) _).trans hlr⟩,
        hα_mul α (h 0)⟩
    · rintro ⟨u, hu⟩
      let α : GroupK H ≃ₗ[ℤ_[p]] GroupK H :=
        { toFun := fun x ↦ (0, fun i ↦ (u : ℤ_[p]) * x.2 i)
          invFun := fun x ↦ (0, fun i ↦ ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * x.2 i)
          left_inv := fun x ↦ Prod.ext (hTsub.elim _ _) (funext fun i ↦ by
            simp [← mul_assoc, Units.inv_mul])
          right_inv := fun x ↦ Prod.ext (hTsub.elim _ _) (funext fun i ↦ by
            simp [← mul_assoc, Units.mul_inv])
          map_add' := fun x y ↦ Prod.ext (hTsub.elim _ _) (funext fun i ↦ mul_add _ _ _)
          map_smul' := fun r x ↦ Prod.ext (hTsub.elim _ _) (funext fun i ↦ by
            simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) }
      refine ⟨α, funext fun i ↦ ?_⟩; fin_cases i
      exact Prod.ext (hTsub.elim _ _) (funext fun j ↦ by fin_cases j; exact hu)
  have hFixCard : Nat.card (AutFixInj (cokerPiShortExact H h hFin)) = 1 := by
    have hh0 : (h 0).2 0 ≠ 0 := fun hzero ↦ by
      have h0eq : h 0 = 0 := Prod.ext (hTsub.elim _ _) (funext fun i ↦ by fin_cases i; exact hzero)
      have hmap0 : (cokerPiShortExact H h hFin).inj (Pi.single 0 1) =
          (cokerPiShortExact H h hFin).inj 0 := by
        rw [cokerPiShortExact_inj, homPadicPiLinearEquiv_symm_apply, map_zero]; simp [h0eq]
      have h10 := congr_fun ((cokerPiShortExact H h hFin).inj_injective hmap0) 0
      simp at h10
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun ⟨α, hα⟩ ⟨β, hβ⟩ ↦ ?_⟩, ⟨1⟩⟩
    have hfix : ∀ (γ : GroupK H ≃ₗ[ℤ_[p]] GroupK H), γ ∈ AutFixInj (cokerPiShortExact H h hFin) →
        γ = 1 := fun γ hγ ↦ by
      have hγh : γ (h 0) = h 0 := by
        simpa [cokerPiShortExact_inj, homPadicPiLinearEquiv_symm_apply] using
          LinearMap.congr_fun (mem_autFixInj.mp hγ) (Pi.single 0 1)
      have hγe : (γ e1).2 0 = 1 :=
        mul_right_cancel₀ hh0 ((hγh ▸ hα_mul γ (h 0)).symm.trans (one_mul _).symm)
      exact LinearEquiv.ext fun x ↦ Prod.ext (hTsub.elim _ _) (funext fun i ↦ by
        fin_cases i; simpa [hγe] using hα_mul γ x)
    exact Subtype.ext ((hfix α hα).trans (hfix β hβ).symm)
  refine ⟨hset, ?_⟩
  change (haarProb (Fin 1 → GroupK H)).real _ =
    (((p : ℝ) - 1) / p) / (Nat.card (GroupK H ⧸ cokerPiSubmodule p 1 h) : ℝ)
  rw [haarProb_autOrbit_groupK_one H hFin, hTcard, hAutTcard, hFixCard]; simp

end OrbitStabilizer

/-! ### 2. Exact-Sequence Reversibility -/

section ExactSeqReversibility

/-- Compose the right projection of a short exact sequence with an $R$-linear isomorphism
`eG : G₁ ≃ₗ[R] G₂`. -/
def ShortExactExt.mapRight {R N E G₁ G₂ : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    [AddCommGroup E] [Module R E] [AddCommGroup G₁] [Module R G₁]
    [AddCommGroup G₂] [Module R G₂] (S : ShortExactExt R N E G₁) (eG : G₁ ≃ₗ[R] G₂) :
    ShortExactExt R N E G₂ where
  inj := S.inj
  proj := eG.toLinearMap.comp S.proj
  inj_injective := S.inj_injective
  proj_surjective := eG.surjective.comp S.proj_surjective
  range_eq_ker := by
    rw [S.range_eq_ker]
    ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      EmbeddingLike.map_eq_zero_iff]

@[simp, grind =]
lemma ShortExactExt.mapRight_inj {R N E G₁ G₂ : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    [AddCommGroup E] [Module R E] [AddCommGroup G₁] [Module R G₁]
    [AddCommGroup G₂] [Module R G₂] (S : ShortExactExt R N E G₁) (eG : G₁ ≃ₗ[R] G₂) :
    (S.mapRight eG).inj = S.inj := by rfl

@[simp, grind =]
lemma ShortExactExt.mapRight_proj_apply {R N E G₁ G₂ : Type*} [CommRing R] [AddCommGroup N]
    [Module R N] [AddCommGroup E] [Module R E] [AddCommGroup G₁] [Module R G₁]
    [AddCommGroup G₂] [Module R G₂] (S : ShortExactExt R N E G₁) (eG : G₁ ≃ₗ[R] G₂) (x : E) :
    (S.mapRight eG).proj x = eG (S.proj x) := by rfl

/-- Exact sequence $0 \to \mathbb{Z}_p^k \to \mathrm{GroupK}\,H \to \mathrm{Group0}\,G \to 0$
induced by `h : Fin k → GroupK H` and an additive isomorphism
`eQ : (GroupK H ⧸ cokerPiSubmodule p k h) ≃+ Group0 G`. -/
noncomputable def cokerPiShortExactEquiv {p k : ℕ} [Fact p.Prime] {G : X0 p} (H : Xk p k)
    (h : Fin k → GroupK H) (hFin : Finite (GroupK H ⧸ cokerPiSubmodule p k h))
    (eQ : (GroupK H ⧸ cokerPiSubmodule p k h) ≃+ Group0 G) :
    ShortExactExt ℤ_[p] (Fin k → ℤ_[p]) (GroupK H) (Group0 G) :=
  (cokerPiShortExact H h hFin).mapRight
    ((padicLinearEquivEquivAddEquiv (injective_of_finite_quotient_cokerPiSubmodule H h hFin).2).symm
      eQ)

lemma cokerPiShortExactEquiv_def {p k : ℕ} [Fact p.Prime] {G : X0 p} (H : Xk p k)
    (h : Fin k → GroupK H) (hFin : Finite (GroupK H ⧸ cokerPiSubmodule p k h))
    (eQ : (GroupK H ⧸ cokerPiSubmodule p k h) ≃+ Group0 G) :
    cokerPiShortExactEquiv H h hFin eQ =
      (cokerPiShortExact H h hFin).mapRight
        ((padicLinearEquivEquivAddEquiv
          (injective_of_finite_quotient_cokerPiSubmodule H h hFin).2).symm eQ) := by rfl

@[simp, grind =]
lemma cokerPiShortExactEquiv_inj {p k : ℕ} [Fact p.Prime] {G : X0 p} (H : Xk p k)
    (h : Fin k → GroupK H) (hFin : Finite (GroupK H ⧸ cokerPiSubmodule p k h))
    (eQ : (GroupK H ⧸ cokerPiSubmodule p k h) ≃+ Group0 G) :
    (cokerPiShortExactEquiv H h hFin eQ).inj =
      (homPadicPiLinearEquiv p k (GroupK H)).symm h := by
  rw [cokerPiShortExactEquiv_def, ShortExactExt.mapRight_inj, cokerPiShortExact_inj]

@[simp, grind =]
lemma cokerPiShortExactEquiv_proj_apply {p k : ℕ} [Fact p.Prime] {G : X0 p} (H : Xk p k)
    (h : Fin k → GroupK H) (hFin : Finite (GroupK H ⧸ cokerPiSubmodule p k h))
    (eQ : (GroupK H ⧸ cokerPiSubmodule p k h) ≃+ Group0 G) (x : GroupK H) :
    (cokerPiShortExactEquiv H h hFin eQ).proj x = eQ (Submodule.Quotient.mk x) := by
  rw [cokerPiShortExactEquiv_def, ShortExactExt.mapRight_proj_apply, cokerPiShortExact_proj,
    Submodule.mkQ_apply, padicLinearEquivEquivAddEquiv_symm_apply]

/-- Rank-$k$ Exact-Sequence Reversibility (`\label{kauxiliarygeneralselfadjtheorem}`, L2672 &
`\label{thm:exactseq}`, L1747): for any short exact sequence
$e : 0 \to \mathbb{Z}_p^k \xrightarrow{h} \mathrm{GroupK}\,H \to \mathrm{Group0}\,G \to 0$,
$\mu_0(G) \mathbb{P}(\mathrm{Aut}(G) \circ e) = \mu_k(H) \nu(\mathrm{Aut}(H) \circ h) =
\frac{c_0}{|\mathrm{Aut}(e)| |G|^k}$. -/
theorem kauxiliarygeneralselfadjtheorem {p k : ℕ} [Fact p.Prime] (G : X0 p) (H : Xk p k)
    (h : Fin k → GroupK H) (hFin : Finite (GroupK H ⧸ cokerPiSubmodule p k h))
    (eQ : (GroupK H ⧸ cokerPiSubmodule p k h) ≃+ Group0 G) :
    let e := cokerPiShortExactEquiv H h hFin eQ
    mu0 p G * ((Nat.card (MulAction.orbit (Group0 G ≃ₗ[ℤ_[p]] Group0 G) e.extClass) : ℝ) /
        (Nat.card (ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)) : ℝ)) =
      muk p k H * (haarProb (Fin k → GroupK H)).real
        {g | ∃ α : GroupK H ≃ₗ[ℤ_[p]] GroupK H, g = fun i ↦ α (h i)} ∧
      muk p k H * (haarProb (Fin k → GroupK H)).real
        {g | ∃ α : GroupK H ≃ₗ[ℤ_[p]] GroupK H, g = fun i ↦ α (h i)} =
      c0 p / ((Nat.card (ShortExactAuto e) : ℝ) * (Nat.card (Group0 G) : ℝ) ^ k) := by
  dsimp only
  let e := cokerPiShortExactEquiv H h hFin eQ
  have hL := mu0_mul_prob_autOrbit_extClass_shortExact e
  have hR := muk_mul_haarProb_autOrbit_groupK H hFin
  have hFix : AutFixInj e = AutFixInj (cokerPiShortExact H h hFin) := by
    ext α; simp [e]
  have hAut : Nat.card (AutFixInj (cokerPiShortExact H h hFin)) = Nat.card (ShortExactAuto e) := by
    rw [← hFix]
    exact Nat.card_congr (autFixInjMulEquivShortExactAuto e).toEquiv
  have hQ : Nat.card (GroupK H ⧸ cokerPiSubmodule p k h) = Nat.card (Group0 G) :=
    Nat.card_congr eQ.toEquiv
  rw [hAut, hQ] at hR
  exact ⟨(hL.1.trans hL.2.1).trans hR.symm, hR⟩

/-- Rank-$1$ Exact-Sequence Reversibility (`\label{auxiliarygeneralselfadjtheorem}`, L2265 &
`\label{thm:exactseq}`, L1747): specialization to $k = 1$. -/
theorem auxiliarygeneralselfadjtheorem {p : ℕ} [Fact p.Prime] (G : X0 p) (H : Xk p 1)
    (h : Fin 1 → GroupK H) (hFin : Finite (GroupK H ⧸ cokerPiSubmodule p 1 h))
    (eQ : (GroupK H ⧸ cokerPiSubmodule p 1 h) ≃+ Group0 G) :
    let e := cokerPiShortExactEquiv H h hFin eQ
    mu0 p G * ((Nat.card (MulAction.orbit (Group0 G ≃ₗ[ℤ_[p]] Group0 G) e.extClass) : ℝ) /
        (Nat.card (ExtClass ℤ_[p] (Fin 1 → ℤ_[p]) (Group0 G)) : ℝ)) =
      muk p 1 H * (haarProb (Fin 1 → GroupK H)).real
        {g | ∃ α : GroupK H ≃ₗ[ℤ_[p]] GroupK H, g = fun i ↦ α (h i)} ∧
      muk p 1 H * (haarProb (Fin 1 → GroupK H)).real
        {g | ∃ α : GroupK H ≃ₗ[ℤ_[p]] GroupK H, g = fun i ↦ α (h i)} =
      c0 p / ((Nat.card (ShortExactAuto e) : ℝ) * (Nat.card (Group0 G) : ℝ)) := by
  simpa only [pow_one] using kauxiliarygeneralselfadjtheorem G H h hFin eQ

end ExactSeqReversibility

/-! ### 3. Orbit Bijection, Detailed Balance, and Normalization -/

section DetailedBalance

/-- `ShortExactExt.mapRight` translates `extClass` by the `MulAction` of `G ≃ₗ[R] G`. -/
theorem ShortExactExt.extClass_mapRight {R N E G : Type*} [CommRing R] [AddCommGroup N]
    [Module R N] [AddCommGroup E] [Module R E] [AddCommGroup G] [Module R G]
    (S : ShortExactExt R N E G) (β : G ≃ₗ[R] G) :
    (S.mapRight β).extClass = β • S.extClass := by
  rw [linearEquiv_smul_extClass, ExtClass.pullback_extClass, extClass_eq_iff]
  exact ⟨{
    equiv :=
      { toFun := fun y ↦ ⟨(β (S.proj y), y),
          ShortExactExt.mem_pullbackSubmodule.mpr (β.symm_apply_apply (S.proj y)).symm⟩
        invFun := fun p ↦ p.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨g, y⟩, hy⟩ ↦ Subtype.ext <| Prod.ext
          ((congr_arg β (ShortExactExt.mem_pullbackSubmodule.mp hy)).trans
            (β.apply_symm_apply g)) rfl
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (by simp) rfl)
        map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (by simp) rfl) }
    comp_inj := LinearMap.ext fun n ↦ Subtype.ext <| by
      rw [ShortExactExt.coe_pullbackLinear_inj]
      exact Prod.ext (by change β (S.proj (S.inj n)) = 0; rw [S.proj_inj, map_zero]) rfl
    proj_comp := LinearMap.ext fun y ↦ ShortExactExt.pullbackLinear_proj_apply S _ _ }⟩

/-- The `Aut(G)`-action on `ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)` preserves `midClassK`. -/
theorem midClassK_smul {p k : ℕ} [Fact p.Prime] (G : X0 p) (β : Group0 G ≃ₗ[ℤ_[p]] Group0 G)
    (c : ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)) :
    midClassK p k G (β • c) = midClassK p k G c := by
  let S := c.shortExact
  let H := midClassK p k G c
  have hc : S.extClass = c := c.shortExact_extClass
  obtain ⟨eMid⟩ := (midClassK_extClass S H).mp (by rw [hc])
  rw [← hc, ← S.extClass_mapRight β]
  exact ((midClassK_extClass (S.mapRight β) H).mpr ⟨eMid⟩).trans (congr_arg _ hc.symm)

/-- `Setoid` of $\mathrm{Aut}(G)$-orbits on extension classes
$c \in \mathrm{Ext}^1_{\mathbb{Z}_p}(\mathrm{Group0}\,G, \mathbb{Z}_p^k)$ with middle class
`H : Xk p k`. -/
def extOrbitSetoid (p k : ℕ) [Fact p.Prime] (G : X0 p) (H : Xk p k) :
    Setoid {c : ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G) // midClassK p k G c = H} where
  r c₁ c₂ := ∃ β : Group0 G ≃ₗ[ℤ_[p]] Group0 G, β • c₁.1 = c₂.1
  iseqv :=
    { refl := fun c ↦ ⟨1, one_smul _ c.1⟩
      symm := fun ⟨β, hβ⟩ ↦ ⟨β⁻¹, by rw [← hβ, inv_smul_smul]⟩
      trans := fun ⟨β₁, h₁⟩ ⟨β₂, h₂⟩ ↦ ⟨β₂ * β₁, by rw [mul_smul, h₁, h₂]⟩ }

lemma extOrbitSetoid_def (p k : ℕ) [Fact p.Prime] (G : X0 p) (H : Xk p k) :
    (extOrbitSetoid p k G H).r = fun c₁ c₂ ↦
      ∃ β : Group0 G ≃ₗ[ℤ_[p]] Group0 G, β • c₁.1 = c₂.1 := by rfl

@[simp, grind =]
lemma extOrbitSetoid_iff {p k : ℕ} [Fact p.Prime] {G : X0 p} {H : Xk p k}
    (c₁ c₂ : {c : ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G) // midClassK p k G c = H}) :
    extOrbitSetoid p k G H c₁ c₂ ↔
      ∃ β : Group0 G ≃ₗ[ℤ_[p]] Group0 G, β • c₁.1 = c₂.1 := by rfl

/-- `Fintype` instance on `Quotient (extOrbitSetoid p k G H)`. -/
noncomputable scoped instance instFintypeQuotientExtOrbitSetoid {p k : ℕ} [Fact p.Prime]
    (G : X0 p) (H : Xk p k) : Fintype (Quotient (extOrbitSetoid p k G H)) := by
  classical
  exact Fintype.ofFinite _

/-- `Setoid` of $\mathrm{Aut}(H)$-orbits on tuples $h \in (\mathrm{GroupK}\,H)^k$ with
cokernel additively isomorphic to `Group0 G`. -/
def injOrbitSetoid (p k : ℕ) [Fact p.Prime] (H : Xk p k) (G : X0 p) :
    Setoid {h : Fin k → GroupK H //
      Nonempty ((GroupK H ⧸ cokerPiSubmodule p k h) ≃+ Group0 G)} where
  r h₁ h₂ := ∃ α : GroupK H ≃ₗ[ℤ_[p]] GroupK H, h₂.1 = fun i ↦ α (h₁.1 i)
  iseqv :=
    { refl := fun _ ↦ ⟨LinearEquiv.refl _ _, rfl⟩
      symm := fun ⟨α, hα⟩ ↦
        ⟨α.symm, funext fun i ↦ by rw [hα]; exact (α.symm_apply_apply _).symm⟩
      trans := fun ⟨α₁, h₁⟩ ⟨α₂, h₂⟩ ↦
        ⟨α₁.trans α₂, funext fun i ↦ by dsimp; rw [h₂, h₁]⟩ }

lemma injOrbitSetoid_def (p k : ℕ) [Fact p.Prime] (H : Xk p k) (G : X0 p) :
    (injOrbitSetoid p k H G).r = fun h₁ h₂ ↦
      ∃ α : GroupK H ≃ₗ[ℤ_[p]] GroupK H, h₂.1 = fun i ↦ α (h₁.1 i) := by rfl

@[simp, grind =]
lemma injOrbitSetoid_iff {p k : ℕ} [Fact p.Prime] {H : Xk p k} {G : X0 p}
    (h₁ h₂ : {h : Fin k → GroupK H //
      Nonempty ((GroupK H ⧸ cokerPiSubmodule p k h) ≃+ Group0 G)}) :
    injOrbitSetoid p k H G h₁ h₂ ↔
      ∃ α : GroupK H ≃ₗ[ℤ_[p]] GroupK H, h₂.1 = fun i ↦ α (h₁.1 i) := by rfl

/-- Finiteness of `GroupK H ⧸ cokerPiSubmodule p k h` from an additive isomorphism with
`Group0 G`. -/
lemma finite_of_nonempty_coker_addEquiv {p k : ℕ} [Fact p.Prime] {H : Xk p k} {G : X0 p}
    {h : Fin k → GroupK H} (hIso : Nonempty ((GroupK H ⧸ cokerPiSubmodule p k h) ≃+ Group0 G)) :
    Finite (GroupK H ⧸ cokerPiSubmodule p k h) :=
  Finite.of_equiv _ hIso.some.symm.toEquiv

private lemma cokerPiShortExactEquiv_eq_orbit {p k : ℕ} [Fact p.Prime] {G : X0 p} {H : Xk p k}
    {h₁ h₂ : Fin k → GroupK H}
    (hFin₁ : Finite (GroupK H ⧸ cokerPiSubmodule p k h₁))
    (hFin₂ : Finite (GroupK H ⧸ cokerPiSubmodule p k h₂))
    (eQ₁ : (GroupK H ⧸ cokerPiSubmodule p k h₁) ≃+ Group0 G)
    (eQ₂ : (GroupK H ⧸ cokerPiSubmodule p k h₂) ≃+ Group0 G)
    (hα : ∃ α : GroupK H ≃ₗ[ℤ_[p]] GroupK H, h₂ = fun i ↦ α (h₁ i)) :
    ∃ β : Group0 G ≃ₗ[ℤ_[p]] Group0 G,
      β • (cokerPiShortExactEquiv H h₁ hFin₁ eQ₁).extClass =
        (cokerPiShortExactEquiv H h₂ hFin₂ eQ₂).extClass := by
  obtain ⟨α, rfl⟩ := hα
  let S₁ := cokerPiShortExactEquiv H h₁ hFin₁ eQ₁
  let S₂ := cokerPiShortExactEquiv H (fun i ↦ α (h₁ i)) hFin₂ eQ₂
  have hcomp_inj : α.toLinearMap.comp S₁.inj = S₂.inj := LinearMap.ext fun v ↦ by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, cokerPiShortExactEquiv_inj,
      cokerPiShortExactEquiv_inj, homPadicPiLinearEquiv_symm_apply,
      homPadicPiLinearEquiv_symm_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul α (v i) (h₁ i)
  have hcomp_inj_symm : α.symm.toLinearMap.comp S₂.inj = S₁.inj := LinearMap.ext fun v ↦
    α.injective (by simpa using (LinearMap.congr_fun hcomp_inj v).symm)
  have hker₁ : LinearMap.ker S₁.proj ≤ LinearMap.ker (S₂.proj.comp α.toLinearMap) := by
    rw [← S₁.range_eq_ker]
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hαv : α (S₁.inj v) = S₂.inj v := LinearMap.congr_fun hcomp_inj v
    rw [hαv]
    exact S₂.proj_inj v
  have hker₂ : LinearMap.ker S₂.proj ≤ LinearMap.ker (S₁.proj.comp α.symm.toLinearMap) := by
    rw [← S₂.range_eq_ker]
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hαv : α.symm (S₂.inj v) = S₁.inj v := LinearMap.congr_fun hcomp_inj_symm v
    rw [hαv]
    exact S₁.proj_inj v
  let eQ1 := S₁.proj.quotKerEquivOfSurjective S₁.proj_surjective
  let eQ2 := S₂.proj.quotKerEquivOfSurjective S₂.proj_surjective
  let qFun := ((LinearMap.ker S₁.proj).liftQ (S₂.proj.comp α.toLinearMap) hker₁).comp
    eQ1.symm.toLinearMap
  let qInv := ((LinearMap.ker S₂.proj).liftQ (S₁.proj.comp α.symm.toLinearMap) hker₂).comp
    eQ2.symm.toLinearMap
  have hqFun : ∀ x, qFun (S₁.proj x) = S₂.proj (α x) := fun x ↦ by
    have hmk : eQ1.symm (S₁.proj x) = Submodule.Quotient.mk x := eQ1.injective (by simp [eQ1])
    simp [qFun, hmk]
  have hqInv : ∀ x, qInv (S₂.proj x) = S₁.proj (α.symm x) := fun x ↦ by
    have hmk : eQ2.symm (S₂.proj x) = Submodule.Quotient.mk x := eQ2.injective (by simp [eQ2])
    simp [qInv, hmk]
  let β : Group0 G ≃ₗ[ℤ_[p]] Group0 G := LinearEquiv.ofLinearMap qFun qInv
    (LinearMap.ext fun g ↦ by obtain ⟨x, rfl⟩ := S₂.proj_surjective g; simp [hqInv, hqFun])
    (LinearMap.ext fun g ↦ by obtain ⟨x, rfl⟩ := S₁.proj_surjective g; simp [hqFun, hqInv])
  refine ⟨β, ?_⟩
  rw [← S₁.extClass_mapRight β, extClass_eq_iff]
  exact ⟨{ equiv := α, comp_inj := hcomp_inj, proj_comp := LinearMap.ext fun x ↦ (hqFun x).symm }⟩

private noncomputable def injToExtQuot {p k : ℕ} [Fact p.Prime] (G : X0 p) (H : Xk p k) :
    Quotient (injOrbitSetoid p k H G) → Quotient (extOrbitSetoid p k G H) :=
  Quotient.lift
    (fun h ↦ Quotient.mk (extOrbitSetoid p k G H)
      ⟨(cokerPiShortExactEquiv H h.1 (finite_of_nonempty_coker_addEquiv h.2) h.2.some).extClass,
        (midClassK_extClass _ H).mpr ⟨LinearEquiv.refl _ _⟩⟩)
    fun _ _ hrel ↦ Quotient.sound (cokerPiShortExactEquiv_eq_orbit _ _ _ _ hrel)

private lemma bijective_injToExtQuot {p k : ℕ} [Fact p.Prime] (G : X0 p) (H : Xk p k) :
    Bijective (injToExtQuot G H) := by
  refine ⟨fun q₁ q₂ hEq ↦ ?_, fun q ↦ ?_⟩
  · induction q₁ using Quotient.inductionOn' with | h h₁ =>
    induction q₂ using Quotient.inductionOn' with | h h₂ =>
    obtain ⟨β, hβ⟩ := Quotient.exact hEq
    let S₁ := cokerPiShortExactEquiv H h₁.1 (finite_of_nonempty_coker_addEquiv h₁.2) h₁.2.some
    let S₂ := cokerPiShortExactEquiv H h₂.1 (finite_of_nonempty_coker_addEquiv h₂.2) h₂.2.some
    have hS : (S₁.mapRight β).extClass = S₂.extClass := (S₁.extClass_mapRight β).trans hβ
    obtain ⟨e⟩ := (extClass_eq_iff (S₁.mapRight β) S₂).mp hS
    refine Quotient.sound ⟨e.equiv, funext fun i ↦ ?_⟩
    have hi := e.equiv_inj (Pi.single i 1)
    have h1 : S₁.inj (Pi.single i 1) = h₁.1 i := by
      simp [S₁, homPadicPiLinearEquiv_symm_apply]
    have h2 : S₂.inj (Pi.single i 1) = h₂.1 i := by
      simp [S₂, homPadicPiLinearEquiv_symm_apply]
    simpa [h1, h2] using hi.symm
  · induction q using Quotient.inductionOn' with | h c =>
    let S := c.1.shortExact
    have hSc : S.extClass = c.1 := c.1.shortExact_extClass
    obtain ⟨eMid⟩ := (midClassK_extClass S H).mp (hSc.symm ▸ c.2)
    let injH : (Fin k → ℤ_[p]) →ₗ[ℤ_[p]] GroupK H := eMid.toLinearMap.comp S.inj
    let projH : GroupK H →ₗ[ℤ_[p]] Group0 G := S.proj.comp eMid.symm.toLinearMap
    let h := homPadicPiLinearEquiv p k (GroupK H) injH
    have hinjH : (homPadicPiLinearEquiv p k (GroupK H)).symm h = injH :=
      (homPadicPiLinearEquiv p k (GroupK H)).symm_apply_apply injH
    have hker : cokerPiSubmodule p k h = LinearMap.ker projH := by
      rw [← range_homPadicPiLinearEquiv_symm, hinjH]
      ext x
      simp only [LinearMap.mem_range, LinearMap.mem_ker, injH, projH, LinearMap.comp_apply,
        LinearEquiv.coe_coe]
      refine ⟨fun ⟨n, hn⟩ ↦ by rw [← hn, eMid.symm_apply_apply, S.proj_inj], fun hx ↦ ?_⟩
      obtain ⟨n, hn⟩ := S.exists_inj_of_proj_eq_zero hx
      exact ⟨n, eMid.symm.injective (by simpa using hn)⟩
    have hsurj : Surjective projH := S.proj_surjective.comp eMid.symm.surjective
    let eQL : (GroupK H ⧸ cokerPiSubmodule p k h) ≃ₗ[ℤ_[p]] Group0 G :=
      (Submodule.quotEquivOfEq _ _ hker).trans (projH.quotKerEquivOfSurjective hsurj)
    let hSub : {h : Fin k → GroupK H //
        Nonempty ((GroupK H ⧸ cokerPiSubmodule p k h) ≃+ Group0 G)} := ⟨h, ⟨eQL.toAddEquiv⟩⟩
    have hFin : Finite (GroupK H ⧸ cokerPiSubmodule p k h) :=
      finite_of_nonempty_coker_addEquiv hSub.2
    have hEqS : (cokerPiShortExactEquiv H h hFin eQL.toAddEquiv).extClass = c.1 := by
      rw [← hSc, eq_comm, extClass_eq_iff]
      refine ⟨{
        equiv := eMid
        comp_inj := by rw [cokerPiShortExactEquiv_inj, hinjH]
        proj_comp := LinearMap.ext fun y ↦ by
          rw [LinearMap.comp_apply, LinearEquiv.coe_coe, cokerPiShortExactEquiv_proj_apply]
          change eQL (Submodule.Quotient.mk (eMid y)) = S.proj y
          change projH (eMid y) = S.proj y
          simp [projH] }⟩
    obtain ⟨β, hβ⟩ := cokerPiShortExactEquiv_eq_orbit hFin hFin hSub.2.some eQL.toAddEquiv
      ⟨LinearEquiv.refl _ _, rfl⟩
    refine ⟨Quotient.mk (injOrbitSetoid p k H G) hSub, Quotient.sound ⟨β, ?_⟩⟩
    exact hβ.trans hEqS

/-- Canonical bijection between $\mathrm{Aut}(G)$-orbits in
$\{ c \in \mathrm{Ext}^1_{\mathbb{Z}_p}(G, \mathbb{Z}_p^k) \mid \mathrm{midClassK}(c) = H \}$
and $\mathrm{Aut}(H)$-orbits in
$\{ h \in (\mathrm{GroupK}\,H)^k \mid H / \mathrm{im}(h) \simeq G \}$. -/
noncomputable def extOrbitEquivInjOrbit (p k : ℕ) [Fact p.Prime] (G : X0 p) (H : Xk p k) :
    Quotient (extOrbitSetoid p k G H) ≃ Quotient (injOrbitSetoid p k H G) :=
  (Equiv.ofBijective (injToExtQuot G H) (bijective_injToExtQuot G H)).symm

/-- `Fintype` instance on `Quotient (injOrbitSetoid p k H G)`. -/
noncomputable scoped instance instFintypeQuotientInjOrbitSetoid {p k : ℕ} [Fact p.Prime]
    (H : Xk p k) (G : X0 p) : Fintype (Quotient (injOrbitSetoid p k H G)) :=
  Fintype.ofEquiv _ (extOrbitEquivInjOrbit p k G H)

lemma extOrbitEquivInjOrbit_symm_apply {p k : ℕ} [Fact p.Prime] (G : X0 p) (H : Xk p k)
    (h : {h : Fin k → GroupK H // Nonempty ((GroupK H ⧸ cokerPiSubmodule p k h) ≃+ Group0 G)})
    (eQ : (GroupK H ⧸ cokerPiSubmodule p k h.1) ≃+ Group0 G) :
    (extOrbitEquivInjOrbit p k G H).symm ⟦h⟧ =
      ⟦⟨(cokerPiShortExactEquiv H h.1 (finite_of_nonempty_coker_addEquiv h.2) eQ).extClass,
        (midClassK_extClass _ H).mpr ⟨LinearEquiv.refl _ _⟩⟩⟧ := by
  change injToExtQuot G H ⟦h⟧ = _
  exact Quotient.sound (cokerPiShortExactEquiv_eq_orbit _ _ _ _ ⟨LinearEquiv.refl _ _, rfl⟩)

private lemma continuous_finset_sum' {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : Continuous fun x ↦ f a x + ∑ i ∈ s, f i x :=
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1

private lemma isClosed_autOrbit_groupK {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (h : Fin k → GroupK H) :
    IsClosed {g : Fin k → GroupK H | ∃ α : GroupK H ≃ₗ[ℤ_[p]] GroupK H, g = fun i ↦ α (h i)} := by
  let Kmat : Set (Matrix (Fin k) (Fin k) ℤ_[p]) := {A | PadicInt.toZMod A.det ≠ 0}
  have hK_cpt : IsCompact Kmat :=
    (IsOpen.isClosed_compl (isOpen_discrete {0} |>.preimage
      (PadicInt.continuous_toZMod.comp continuous_id.matrix_det))).isCompact
  let f : (Group0 H.tors ≃+ Group0 H.tors) → (Fin k → Group0 H.tors) →
      Matrix (Fin k) (Fin k) ℤ_[p] → (Fin k → GroupK H) := fun αT τ A i ↦
    ((padicLinearEquivEquivAddEquiv (isAddPGroup_group0 H.tors)).symm αT (h i).1 +
        ∑ j : Fin k, (h i).2 j • τ j,
      A.mulVec (h i).2)
  have hf_cont : ∀ αT τ, Continuous (f αT τ) := fun αT τ ↦ continuous_pi fun i ↦ by
    refine Continuous.prodMk continuous_const (continuous_pi fun r ↦ ?_)
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finset_sum' Finset.univ fun s _ ↦ ?_
    have hentry : Continuous (fun A : Matrix (Fin k) (Fin k) ℤ_[p] ↦ A r s) :=
      (continuous_apply s).comp (continuous_apply (A := fun _ : Fin k ↦ Fin k → ℤ_[p]) r)
    exact hentry.mul continuous_const
  have hunion : {g : Fin k → GroupK H |
        ∃ α : GroupK H ≃ₗ[ℤ_[p]] GroupK H, g = fun i ↦ α (h i)} =
      ⋃ (αT : Group0 H.tors ≃+ Group0 H.tors) (τ : Fin k → Group0 H.tors),
        f αT τ '' Kmat := by
    ext g; simp only [mem_ofPred_eq, mem_iUnion, mem_image, Kmat, ne_eq]; constructor
    · rintro ⟨α, rfl⟩
      refine ⟨autTorsOfAutGroupK H α, fun i ↦ (α (0, Pi.single i 1)).1,
        (autFreeMatrixOfAutGroupK H α : Matrix (Fin k) (Fin k) ℤ_[p]), ?_, funext fun i ↦ ?_⟩
      · intro hdet
        exact PadicInt.not_isUnit_iff_dvd.mpr ((PadicInt.toZMod_eq_zero_iff_dvd _).mp hdet)
          (Matrix.isUnit_det_of_invertible _)
      · have hbuild := LinearEquiv.congr_fun (eq_buildAutGroupK H α) (h i)
        rw [buildAutGroupK_apply] at hbuild; exact hbuild.symm
    · rintro ⟨αT, τ, A, hA, rfl⟩
      have hu : IsUnit A.det := by
        by_contra hnu
        exact hA ((PadicInt.toZMod_eq_zero_iff_dvd _).mpr (PadicInt.not_isUnit_iff_dvd.mp hnu))
      refine ⟨buildAutGroupK H αT τ (Matrix.GeneralLinearGroup.mk'' A hu), funext fun i ↦ ?_⟩
      rw [buildAutGroupK_apply]; rfl
  have : Finite (Group0 H.tors ≃+ Group0 H.tors) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  rw [hunion]
  exact isClosed_iUnion_of_finite fun αT ↦ isClosed_iUnion_of_finite fun τ ↦
    (hK_cpt.image (hf_cont αT τ)).isClosed

private lemma extOrbit_eq_of_rel {p k : ℕ} [Fact p.Prime] {G : X0 p}
    {c₁ c₂ : ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)}
    (h : ∃ β : Group0 G ≃ₗ[ℤ_[p]] Group0 G, β • c₁ = c₂) :
    MulAction.orbit (Group0 G ≃ₗ[ℤ_[p]] Group0 G) c₁ =
      MulAction.orbit (Group0 G ≃ₗ[ℤ_[p]] Group0 G) c₂ := by
  obtain ⟨β, rfl⟩ := h
  ext x
  exact ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ * β⁻¹, by dsimp only at hγ ⊢; rw [mul_smul, inv_smul_smul, hγ]⟩,
    fun ⟨γ, hγ⟩ ↦ ⟨γ * β, by dsimp only at hγ ⊢; rw [mul_smul, hγ]⟩⟩

/-- Exact Edge-Weight Sum Identity (`\label{cor:weightedgraph}`, L2294 / L2701):
$\mu_0(G) d^{*k}(G, H)$ equals the finite sum over isomorphism classes of short exact sequences
$0 \to \mathbb{Z}_p^k \to \mathrm{GroupK}\,H \to \mathrm{Group0}\,G \to 0$ of
$\frac{c_0}{|\mathrm{Aut}(G, q)| |G|^k}$. -/
theorem mu0_mul_probDkStar_eq_sum_orbits {p k : ℕ} [Fact p.Prime] (G : X0 p) (H : Xk p k) :
    mu0 p G * probDkStar p k G H =
      ∑ q : Quotient (extOrbitSetoid p k G H),
        c0 p / ((Nat.card (MulAction.stabilizer (Group0 G ≃ₗ[ℤ_[p]] Group0 G) q.out.1) : ℝ) *
          (Nat.card (Group0 G) : ℝ) ^ k) := by
  classical
  let AutG := Group0 G ≃ₗ[ℤ_[p]] Group0 G
  let orbSet : Quotient (extOrbitSetoid p k G H) →
      Set {c : ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G) // midClassK p k G c = H} :=
    fun q ↦ {c | Quotient.mk (extOrbitSetoid p k G H) c = q}
  have hdisj : Pairwise (Disjoint on orbSet) := fun q₁ q₂ hne ↦
    Set.disjoint_left.mpr fun c hc₁ hc₂ ↦ hne (hc₁.symm.trans hc₂)
  have hcard_eq : ∀ q : Quotient (extOrbitSetoid p k G H),
      Nat.card (orbSet q) = Nat.card (MulAction.orbit AutG q.out.1) := fun q ↦ by
    refine Nat.card_congr ⟨fun ⟨c, hc⟩ ↦ ⟨c.1, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨⟨x, ?_⟩, ?_⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
    · have hrel : (extOrbitSetoid p k G H).r c q.out :=
        Quotient.exact (hc.trans (Quotient.out_eq q).symm)
      obtain ⟨β, hβ⟩ := hrel
      exact ⟨β⁻¹, by dsimp only; rw [← hβ, inv_smul_smul]⟩
    · obtain ⟨β, rfl⟩ := hx; rw [midClassK_smul, q.out.2]
    · obtain ⟨β, hβ⟩ := hx; dsimp only at hβ
      have hrel : (extOrbitSetoid p k G H).r ⟨x, by rw [← hβ, midClassK_smul, q.out.2]⟩ q.out :=
        ⟨β⁻¹, by dsimp only; rw [← hβ, inv_smul_smul]⟩
      exact (Quotient.sound hrel).trans (Quotient.out_eq q)
  have hcard_sum : Nat.card {c : ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G) //
      midClassK p k G c = H} =
      ∑ q : Quotient (extOrbitSetoid p k G H), Nat.card (MulAction.orbit AutG q.out.1) := by
    let _ : Fintype {c : ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G) //
        midClassK p k G c = H} := Fintype.ofFinite _
    have huniv_fin : (Finset.univ : Finset {c // midClassK p k G c = H}) =
        Finset.biUnion Finset.univ fun q ↦ (Set.toFinite (orbSet q)).toFinset := by
      ext c
      simp only [Finset.mem_univ, Finset.mem_biUnion, Set.Finite.mem_toFinset, true_and, true_iff]
      exact ⟨Quotient.mk _ c, rfl⟩
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, huniv_fin, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← hcard_eq q, Nat.card_eq_fintype_card, ← Set.Finite.card_toFinset (Set.toFinite _)]
    · intro q₁ _ q₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      exact Set.disjoint_left.mp (hdisj hne)
        ((Set.Finite.mem_toFinset _).mp hc₁) ((Set.Finite.mem_toFinset _).mp hc₂)
  rw [probDkStar_def, hcard_sum, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have heq := mu0_mul_prob_autOrbit_extClass G q.out.1
  rwa [natCard_extClass_padic_pi G, Nat.cast_pow] at heq

private lemma nonempty_coker_addEquiv_of_aut {p k : ℕ} [Fact p.Prime] {H : Xk p k} {G : X0 p}
    {h : Fin k → GroupK H} (α : GroupK H ≃ₗ[ℤ_[p]] GroupK H)
    (hIso : Nonempty ((GroupK H ⧸ cokerPiSubmodule p k h) ≃+ Group0 G)) :
    Nonempty ((GroupK H ⧸ cokerPiSubmodule p k (fun i ↦ α (h i))) ≃+ Group0 G) := by
  obtain ⟨eQ⟩ := hIso
  let f : (GroupK H ⧸ cokerPiSubmodule p k (fun i ↦ α (h i))) →+
      (GroupK H ⧸ cokerPiSubmodule p k h) :=
    (Submodule.mapQ _ _ α.symm.toLinearMap <| by
        rw [cokerPiSubmodule_def, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe, α.symm_apply_apply,
          cokerPiSubmodule_def]
        exact Submodule.subset_span ⟨i, rfl⟩).toAddMonoidHom
  let g' : (GroupK H ⧸ cokerPiSubmodule p k h) →+
      (GroupK H ⧸ cokerPiSubmodule p k (fun i ↦ α (h i))) :=
    (Submodule.mapQ _ _ α.toLinearMap <| by
        rw [cokerPiSubmodule_def, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe, cokerPiSubmodule_def]
        exact Submodule.subset_span ⟨i, rfl⟩).toAddMonoidHom
  exact ⟨({
    toFun := f
    invFun := g'
    left_inv := fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ by
      change Submodule.Quotient.mk (α (α.symm x)) = Submodule.Quotient.mk x; rw [α.apply_symm_apply]
    right_inv := fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ by
      change Submodule.Quotient.mk (α.symm (α x)) = Submodule.Quotient.mk x; rw [α.symm_apply_apply]
    map_add' := f.map_add } : _ ≃+ _).trans eQ⟩

private lemma coker_equiv_eq_iUnion_injOrb {p k : ℕ} [Fact p.Prime] (H : Xk p k) (G : X0 p) :
    {h : Fin k → GroupK H | Nonempty ((GroupK H ⧸ cokerPiSubmodule p k h) ≃+ Group0 G)} =
      ⋃ r : Quotient (injOrbitSetoid p k H G),
        {g | ∃ α : GroupK H ≃ₗ[ℤ_[p]] GroupK H, g = fun i ↦ α (r.out.1 i)} := by
  ext g
  simp only [mem_ofPred_eq, mem_iUnion]
  refine ⟨fun hg ↦ ?_, fun ⟨r, α, hα⟩ ↦ hα ▸ nonempty_coker_addEquiv_of_aut α r.out.2⟩
  let gSub : {h : Fin k → GroupK H //
      Nonempty ((GroupK H ⧸ cokerPiSubmodule p k h) ≃+ Group0 G)} := ⟨g, hg⟩
  obtain ⟨α, hα⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (injOrbitSetoid p k H G) gSub))
  exact ⟨Quotient.mk (injOrbitSetoid p k H G) gSub, α, hα⟩

/-- Probability weight on an isomorphism class of short exact sequences
`q : Quotient (extOrbitSetoid p k G H)` induced by $d^{*k}(\mu_0)$ (`\label{eqn:exsequence}`,
L2160): $\mu_0(G) \frac{|\mathrm{Aut}(G) \circ q|}{|\mathrm{Ext}(G, \mathbb{Z}_p^k)|}$. -/
noncomputable def exactSeqExtMeasure {p k : ℕ} [Fact p.Prime] {G : X0 p} {H : Xk p k}
    (q : Quotient (extOrbitSetoid p k G H)) : ℝ :=
  mu0 p G * ((Nat.card (MulAction.orbit (Group0 G ≃ₗ[ℤ_[p]] Group0 G) q.out.1) : ℝ) /
    (Nat.card (ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)) : ℝ))

lemma exactSeqExtMeasure_def {p k : ℕ} [Fact p.Prime] {G : X0 p} {H : Xk p k}
    (q : Quotient (extOrbitSetoid p k G H)) :
    exactSeqExtMeasure q =
      mu0 p G * ((Nat.card (MulAction.orbit (Group0 G ≃ₗ[ℤ_[p]] Group0 G) q.out.1) : ℝ) /
        (Nat.card (ExtClass ℤ_[p] (Fin k → ℤ_[p]) (Group0 G)) : ℝ)) := by rfl

/-- Probability weight on an isomorphism class of short exact sequences
`r : Quotient (injOrbitSetoid p k H G)` induced by $d^k(\mu_k)$ (Lemma L2122):
$\mu_k(H) \nu(\mathrm{Aut}(H) \circ r)$. -/
noncomputable def exactSeqQuotMeasure {p k : ℕ} [Fact p.Prime] {H : Xk p k} {G : X0 p}
    (r : Quotient (injOrbitSetoid p k H G)) : ℝ :=
  muk p k H * (haarProb (Fin k → GroupK H)).real
    {g | ∃ α : GroupK H ≃ₗ[ℤ_[p]] GroupK H, g = fun i ↦ α (r.out.1 i)}

lemma exactSeqQuotMeasure_def {p k : ℕ} [Fact p.Prime] {H : Xk p k} {G : X0 p}
    (r : Quotient (injOrbitSetoid p k H G)) :
    exactSeqQuotMeasure r =
      muk p k H * (haarProb (Fin k → GroupK H)).real
        {g | ∃ α : GroupK H ≃ₗ[ℤ_[p]] GroupK H, g = fun i ↦ α (r.out.1 i)} := by rfl

private lemma exactSeqExtMeasure_eq_quot {p k : ℕ} [Fact p.Prime] {G : X0 p} {H : Xk p k}
    (q : Quotient (extOrbitSetoid p k G H)) :
    exactSeqExtMeasure q = exactSeqQuotMeasure (extOrbitEquivInjOrbit p k G H q) := by
  let eOrb := extOrbitEquivInjOrbit p k G H
  let r := eOrb q
  let h := r.out.1
  let hFin := finite_of_nonempty_coker_addEquiv r.out.2
  let eQ := r.out.2.some
  let e := cokerPiShortExactEquiv H h hFin eQ
  have hAux := kauxiliarygeneralselfadjtheorem G H h hFin eQ
  have hEqOrb : Quotient.mk (extOrbitSetoid p k G H)
      ⟨e.extClass, (midClassK_extClass _ H).mpr ⟨LinearEquiv.refl _ _⟩⟩ = q := by
    rw [← extOrbitEquivInjOrbit_symm_apply G H r.out eQ, Quotient.out_eq r]
    exact eOrb.symm_apply_apply q
  obtain ⟨β, hβ⟩ := Quotient.exact (hEqOrb.trans (Quotient.out_eq q).symm)
  rw [exactSeqExtMeasure_def, exactSeqQuotMeasure_def, ← extOrbit_eq_of_rel ⟨β, hβ⟩]
  exact hAux.1

/-- Detailed Balance (`\label{kgeneralselfadjtheorem}`, L2644): for every prime $p$, $k \in
\mathbb{N}$, $G \in X_0$, and $H \in X_k$,
$\mu_0(G) d^{*k}(G, H) = \mu_k(H) d^k(H, G)$. -/
theorem kgeneralselfadjtheorem {p k : ℕ} [Fact p.Prime] (G : X0 p) (H : Xk p k) :
    mu0 p G * probDkStar p k G H = muk p k H * probDk p k H G := by
  let injOrb : Quotient (injOrbitSetoid p k H G) → Set (Fin k → GroupK H) := fun r ↦
    {g | ∃ α : GroupK H ≃ₗ[ℤ_[p]] GroupK H, g = fun i ↦ α (r.out.1 i)}
  have hdisj : Pairwise (Disjoint on injOrb) := fun r₁ r₂ hne ↦
    Set.disjoint_left.mpr fun g h₁ h₂ ↦ by
      obtain ⟨α₁, rfl⟩ := h₁; obtain ⟨α₂, hg⟩ := h₂
      have hrel : (injOrbitSetoid p k H G).r r₁.out r₂.out :=
        ⟨α₁.trans α₂.symm, funext fun i ↦ by
          change r₂.out.1 i = α₂.symm (α₁ (r₁.out.1 i)); rw [congr_fun hg i, α₂.symm_apply_apply]⟩
      exact hne ((Quotient.out_eq r₁).symm.trans ((Quotient.sound hrel).trans (Quotient.out_eq r₂)))
  have hmeas : ∀ r, MeasurableSet (injOrb r) := fun r ↦
    (isClosed_autOrbit_groupK H r.out.1).measurableSet
  rw [mu0_mul_probDkStar_eq_sum_orbits G H, probDk_def, coker_equiv_eq_iUnion_injOrb H G,
    measureReal_iUnion_fintype hdisj hmeas, Finset.mul_sum]
  refine Fintype.sum_equiv (extOrbitEquivInjOrbit p k G H) _ _ fun q ↦ ?_
  rw [← mu0_mul_prob_autOrbit_extClass G q.out.1, ← exactSeqExtMeasure_def,
    exactSeqExtMeasure_eq_quot q, exactSeqQuotMeasure_def]

/-- Rank-$1$ Detailed Balance (`\label{generalselfadjtheorem}`, L2227):
$\mu_0(G) d^*(G, H) = \mu_1(H) d(H, G)$. -/
theorem generalselfadjtheorem {p : ℕ} [Fact p.Prime] (G : X0 p) (H : Xk p 1) :
    mu0 p G * probDStar p G H = muk p 1 H * probD p H G := by
  rw [probDStar_apply, probD_apply]; exact kgeneralselfadjtheorem G H

/-- Exact-Sequence Measure Theorem (`\label{thm:exactseq}`, L1747–1762, Lemma L2122, and
`\label{eqn:exsequence}`, L2160): the measures induced by $d^{*k}(\mu_0)$ and $d^k(\mu_k)$ on
isomorphism classes of short exact sequences $0 \to \mathbb{Z}_p^k \to \mathrm{GroupK}\,H \to
\mathrm{Group0}\,G \to 0$ agree under `extOrbitEquivInjOrbit p k G H`, both equal
$c_0 / (|\mathrm{Aut}(q)| |G|^k)$, and sum over isomorphism classes to
$\mu_0(G) d^{*k}(G, H) = \mu_k(H) d^k(H, G)$. -/
theorem thm_exactseq_measure {p k : ℕ} [Fact p.Prime] (G : X0 p) (H : Xk p k) :
    (∀ q : Quotient (extOrbitSetoid p k G H),
      exactSeqExtMeasure q = exactSeqQuotMeasure (extOrbitEquivInjOrbit p k G H q) ∧
      exactSeqExtMeasure q =
        c0 p / ((Nat.card (ShortExactAuto q.out.1.shortExact) : ℝ) *
          (Nat.card (Group0 G) : ℝ) ^ k)) ∧
    (∑ q : Quotient (extOrbitSetoid p k G H), exactSeqExtMeasure q) =
      mu0 p G * probDkStar p k G H ∧
    (∑ r : Quotient (injOrbitSetoid p k H G), exactSeqQuotMeasure r) =
      muk p k H * probDk p k H G := by
  have hpt : ∀ q : Quotient (extOrbitSetoid p k G H),
      exactSeqExtMeasure q = exactSeqQuotMeasure (extOrbitEquivInjOrbit p k G H q) ∧
      exactSeqExtMeasure q =
        c0 p / ((Nat.card (ShortExactAuto q.out.1.shortExact) : ℝ) *
          (Nat.card (Group0 G) : ℝ) ^ k) := fun q ↦ by
    refine ⟨exactSeqExtMeasure_eq_quot q, ?_⟩
    rw [exactSeqExtMeasure_def, mu0_mul_prob_autOrbit_extClass G q.out.1]
    have hAut : Nat.card (ShortExactAuto q.out.1.shortExact) =
        Nat.card (MulAction.stabilizer (Group0 G ≃ₗ[ℤ_[p]] Group0 G) q.out.1) := by
      have h1 := Nat.card_congr
        (shortExactAutoMulEquivAutFixExt (isAddPGroup_group0 G) q.out.1.shortExact).toEquiv
      rwa [autFixExt_def, q.out.1.shortExact_extClass] at h1
    rw [hAut]
  have hsumExt : (∑ q : Quotient (extOrbitSetoid p k G H), exactSeqExtMeasure q) =
      mu0 p G * probDkStar p k G H := by
    rw [mu0_mul_probDkStar_eq_sum_orbits G H]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [exactSeqExtMeasure_def, mu0_mul_prob_autOrbit_extClass G q.out.1]
  have hsumQuot : (∑ r : Quotient (injOrbitSetoid p k H G), exactSeqQuotMeasure r) =
      muk p k H * probDk p k H G := by
    rw [← kgeneralselfadjtheorem G H, ← hsumExt]
    exact (Fintype.sum_equiv (extOrbitEquivInjOrbit p k G H) _ _ fun q ↦ (hpt q).1).symm
  exact ⟨hpt, hsumExt, hsumQuot⟩

/-- Rank-$1$ Exact-Sequence Measure Theorem (`\label{thm:exactseq}`, L1747–1762): specialization
of `thm_exactseq_measure` to $k = 1$. -/
theorem thm_exactseq_measure_one {p : ℕ} [Fact p.Prime] (G : X0 p) (H : Xk p 1) :
    (∀ q : Quotient (extOrbitSetoid p 1 G H),
      exactSeqExtMeasure q = exactSeqQuotMeasure (extOrbitEquivInjOrbit p 1 G H q) ∧
      exactSeqExtMeasure q =
        c0 p / ((Nat.card (ShortExactAuto q.out.1.shortExact) : ℝ) *
          (Nat.card (Group0 G) : ℝ))) ∧
    (∑ q : Quotient (extOrbitSetoid p 1 G H), exactSeqExtMeasure q) =
      mu0 p G * probDStar p G H ∧
    (∑ r : Quotient (injOrbitSetoid p 1 H G), exactSeqQuotMeasure r) =
      muk p 1 H * probD p H G := by
  simpa only [pow_one, probDStar_apply, probD_apply] using thm_exactseq_measure G H

private lemma finite_cokerPi_of_det_freeMat_ne_zero {p k : ℕ} [Fact p.Prime] (H : Xk p k)
    (h : Fin k → GroupK H)
    (hdet : (Matrix.of (fun r j : Fin k ↦ (h j).2 r)).det ≠ 0) :
    Finite (GroupK H ⧸ cokerPiSubmodule p k h) := by
  let A : Matrix (Fin k) (Fin k) ℤ_[p] := Matrix.of fun r j ↦ (h j).2 r
  have : Finite (matrixCoker A) := finite_matrixCoker_iff_det_ne_zero.mpr hdet
  let π₂ : GroupK H →ₗ[ℤ_[p]] (Fin k → ℤ_[p]) :=
    LinearMap.snd ℤ_[p] (Group0 H.tors) (Fin k → ℤ_[p])
  have hle : cokerPiSubmodule p k h ≤
      LinearMap.ker ((LinearMap.range A.mulVecLin).mkQ.comp π₂) := by
    rw [cokerPiSubmodule_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨Pi.single j 1, funext fun r ↦ by simp [A, π₂]⟩
  let πbar : (GroupK H ⧸ cokerPiSubmodule p k h) →+ matrixCoker A :=
    ((cokerPiSubmodule p k h).liftQ ((LinearMap.range A.mulVecLin).mkQ.comp π₂) hle).toAddMonoidHom
  let ιT : Group0 H.tors →+ πbar.ker :=
    { toFun := fun t ↦ ⟨Submodule.Quotient.mk (t, 0), by
        rw [AddMonoidHom.mem_ker]
        change Submodule.Quotient.mk (0 : Fin k → ℤ_[p]) = (0 : matrixCoker A)
        exact Submodule.Quotient.mk_zero _⟩
      map_zero' := Subtype.ext (Submodule.Quotient.mk_zero _)
      map_add' := fun a b ↦ Subtype.ext <| by
        change Submodule.Quotient.mk (a + b, (0 : Fin k → ℤ_[p])) =
          Submodule.Quotient.mk (a, (0 : Fin k → ℤ_[p])) +
            Submodule.Quotient.mk (b, (0 : Fin k → ℤ_[p]))
        rw [← Submodule.Quotient.mk_add]
        exact congr_arg Submodule.Quotient.mk (Prod.ext rfl (add_zero _).symm) }
  have hι_surj : Surjective ιT := by
    rintro ⟨q, hq⟩
    obtain ⟨⟨t, v⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [AddMonoidHom.mem_ker] at hq
    change (LinearMap.range A.mulVecLin).mkQ v = 0 at hq
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨c, hc⟩ := hq
    have hc2 : ∑ j : Fin k, c j • (h j).2 = v := by
      rw [← hc]; ext r; simp [A, Matrix.mulVec, dotProduct, mul_comm]
    refine ⟨t - ∑ j : Fin k, c j • (h j).1, Subtype.ext ?_⟩
    change Submodule.Quotient.mk (t - ∑ j : Fin k, c j • (h j).1, 0) =
      Submodule.Quotient.mk (t, v)
    rw [eq_comm, Submodule.Quotient.eq, ← range_homPadicPiLinearEquiv_symm]
    exact ⟨c, Prod.ext (by simp [Prod.fst_sum]) (by simpa [Prod.snd_sum] using hc2)⟩
  let sec : Set.range πbar → (GroupK H ⧸ cokerPiSubmodule p k h) := fun y ↦ y.2.choose
  have hsec : ∀ y : Set.range πbar, πbar (sec y) = y.1 := fun y ↦ y.2.choose_spec
  refine Finite.of_surjective (fun p : Group0 H.tors × Set.range πbar ↦ (ιT p.1).1 + sec p.2) ?_
  intro q
  let y : Set.range πbar := ⟨πbar q, q, rfl⟩
  obtain ⟨t, ht⟩ := hι_surj ⟨q - sec y, by rw [AddMonoidHom.mem_ker, map_sub, hsec y, sub_self]⟩
  exact ⟨(t, y), by dsimp only; rw [congr_arg Subtype.val ht, sub_add_cancel]⟩

/-- Row-sum normalization $\sum_{G \in X_0} d^k(H, G) = 1$ for every $H \in X_k$. -/
theorem hasSum_probDk_one {p k : ℕ} [Fact p.Prime] (H : Xk p k) : HasSum (probDk p k H) 1 := by
  let μ := haarProb (Fin k → GroupK H)
  let S : X0 p → Set (Fin k → GroupK H) := fun G ↦
    {h | Nonempty ((GroupK H ⧸ cokerPiSubmodule p k h) ≃+ Group0 G)}
  have hdisj : Pairwise (Disjoint on S) := fun G₁ G₂ hne ↦ Set.disjoint_left.mpr fun h h₁ h₂ ↦
    hne ((isFiniteAbelianPGroupReps_group0 Fact.out).injective ⟨h₁.some.symm.trans h₂.some⟩)
  have hmeas : ∀ G : X0 p, MeasurableSet (S G) := fun G ↦ by
    rw [show S G = _ from coker_equiv_eq_iUnion_injOrb H G]
    exact MeasurableSet.iUnion fun r ↦ (isClosed_autOrbit_groupK H r.out.1).measurableSet
  have hunion_eq : (⋃ G : X0 p, S G) =
      {h : Fin k → GroupK H | Finite (GroupK H ⧸ cokerPiSubmodule p k h)} := by
    ext h; simp only [mem_iUnion, mem_ofPred_eq, S]
    refine ⟨fun ⟨G, hG⟩ ↦ finite_of_nonempty_coker_addEquiv hG, fun hFin ↦ ?_⟩
    have hP := (injective_of_finite_quotient_cokerPiSubmodule H h hFin).2
    obtain ⟨e⟩ := nonempty_addEquiv_group0_classOf0 p (GroupK H ⧸ cokerPiSubmodule p k h) hP
    exact ⟨classOf0 p _ hP, ⟨e.symm⟩⟩
  let freeMatHom : (Fin k → GroupK H) →+ Matrix (Fin k) (Fin k) ℤ_[p] :=
    ⟨⟨fun h ↦ Matrix.of fun r j ↦ (h j).2 r, by ext r j; rfl⟩, fun _ _ ↦ by ext r j; rfl⟩
  have hcont : Continuous freeMatHom := continuous_matrixOf.mpr <| continuous_pi fun r ↦
    continuous_pi fun j ↦ (continuous_apply r).comp (continuous_snd.comp (continuous_apply j))
  have hsurj : Surjective freeMatHom := fun M ↦ ⟨fun j ↦ (0, fun r ↦ M r j), by ext r j; rfl⟩
  have hcompl_sub : (⋃ G : X0 p, S G)ᶜ ⊆
      freeMatHom ⁻¹' {M : Matrix (Fin k) (Fin k) ℤ_[p] | M.det = 0} := fun h hh ↦ by
    rw [hunion_eq, mem_compl_iff, mem_ofPred_eq] at hh
    by_contra hdet; exact hh (finite_cokerPi_of_det_freeMat_ne_zero H h hdet)
  have hdet_closed : IsClosed {M : Matrix (Fin k) (Fin k) ℤ_[p] | M.det = 0} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  have hcompl_null : μ (⋃ G : X0 p, S G)ᶜ = 0 := by
    refine measure_mono_null hcompl_sub ?_
    rw [← Measure.map_apply hcont.measurable hdet_closed.measurableSet,
      haarProb_map_of_surjective freeMatHom hcont hsurj]
    exact haarProb_matrix_det_eq_zero p k
  have hμ_union : μ (⋃ G : X0 p, S G) = 1 := by
    have hc := measure_compl (MeasurableSet.iUnion hmeas) (measure_ne_top μ _)
    rw [hcompl_null, measure_univ] at hc
    exact le_antisymm (by rw [← measure_univ (μ := μ)]; exact measure_mono (subset_univ _))
      (tsub_eq_zero_iff_le.mp hc.symm)
  have htsum_enn : (∑' G : X0 p, μ (S G)) = 1 := by rw [← measure_iUnion hdisj hmeas, hμ_union]
  have hsum_real := ENNReal.hasSum_toReal (by rw [htsum_enn]; exact ENNReal.one_ne_top)
  rw [← ENNReal.tsum_toReal_eq (fun G ↦ measure_ne_top μ (S G)), htsum_enn,
    ENNReal.toReal_one] at hsum_real
  exact hsum_real.congr_fun fun G ↦ by rw [probDk_def, Measure.real_def]

/-- Rank-$1$ row-sum normalization $\sum_{G \in X_0} d(H, G) = 1$. -/
theorem hasSum_probD_one {p : ℕ} [Fact p.Prime] (H : Xk p 1) : HasSum (probD p H) 1 := by
  rw [probD_def]; exact hasSum_probDk_one H

/-- Upper bound `probDk p k H G ≤ 1`. -/
theorem probDk_le_one {p k : ℕ} [Fact p.Prime] (H : Xk p k) (G : X0 p) :
    probDk p k H G ≤ 1 := by
  rw [probDk_def, Measure.real_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

/-- Total mass normalization $\sum_{H \in X_k} \mu_k(H) = 1$. -/
theorem hasSum_muk_one (p k : ℕ) [Fact p.Prime] : HasSum (muk p k) 1 := by
  let f : X0 p × Xk p k → ℝ := fun q ↦ mu0 p q.1 * probDkStar p k q.1 q.2
  have hf_nn : 0 ≤ f := fun q ↦ mul_nonneg (mu0_pos q.1).le (probDkStar_nonneg q.1 q.2)
  have hrow : ∀ G : X0 p, HasSum (fun H ↦ f (G, H)) (mu0 p G) := fun G ↦ by
    simpa only [f, mul_one] using (hasSum_probDkStar_one (p := p) (k := k) G).mul_left (mu0 p G)
  have hcol : ∀ H : Xk p k, HasSum (fun G ↦ f (G, H)) (muk p k H) := fun H ↦
    (by simpa only [mul_one] using (hasSum_probDk_one H).mul_left (muk p k H) :
      HasSum (fun G ↦ muk p k H * probDk p k H G) (muk p k H)).congr_fun
      fun G ↦ kgeneralselfadjtheorem G H
  have hf_sum : Summable f := (summable_prod_of_nonneg hf_nn).mpr
    ⟨fun G ↦ (hrow G).summable, (hasSum_mu0_one p).summable.congr fun G ↦ (hrow G).tsum_eq.symm⟩
  have hf_swap : Summable (fun q : Xk p k × X0 p ↦ f (q.2, q.1)) :=
    ((Equiv.prodComm (Xk p k) (X0 p)).summable_iff).mpr hf_sum
  refine (((summable_prod_of_nonneg fun q ↦ hf_nn (q.2, q.1)).mp hf_swap).2.congr
    fun H ↦ (hcol H).tsum_eq).hasSum_iff.mpr ?_
  calc
    (∑' H : Xk p k, muk p k H) = ∑' H : Xk p k, ∑' G : X0 p, f (G, H) :=
      tsum_congr fun H ↦ (hcol H).tsum_eq.symm
    _ = ∑' q : Xk p k × X0 p, f (q.2, q.1) :=
      (hf_swap.tsum_prod' fun H ↦ (hcol H).summable).symm
    _ = ∑' q : X0 p × Xk p k, f q := (Equiv.prodComm (Xk p k) (X0 p)).tsum_eq f
    _ = ∑' G : X0 p, ∑' H : Xk p k, f (G, H) := hf_sum.tsum_prod' fun G ↦ (hrow G).summable
    _ = ∑' G : X0 p, mu0 p G := tsum_congr fun G ↦ (hrow G).tsum_eq
    _ = 1 := tsum_mu0 p

/-- Rank-$1$ normalization $\sum_{H \in X_1} \mu_1(H) = 1$. -/
theorem hasSum_mu1_one (p : ℕ) [Fact p.Prime] : HasSum (muk p 1) 1 :=
  hasSum_muk_one p 1

/-- Detailed balance for the composite kernel $\Delta_0^{\mathbb{Z}_p^k}$:
$\mu_0(G) \Delta_0^{\mathbb{Z}_p^k}(G, G') = \mu_0(G') \Delta_0^{\mathbb{Z}_p^k}(G', G)$. -/
theorem probDelta0K_reversible {p k : ℕ} [Fact p.Prime] (G G' : X0 p) :
    mu0 p G * probDelta0K p k G G' = mu0 p G' * probDelta0K p k G' G := by
  have hs : ∀ A B : X0 p, Summable (fun H : Xk p k ↦ probDkStar p k A H * probDk p k H B) :=
    fun A B ↦ Summable.of_nonneg_of_le
      (fun H ↦ mul_nonneg (probDkStar_nonneg A H) (probDk_nonneg H B))
      (fun H ↦ mul_le_of_le_one_right (probDkStar_nonneg A H) (probDk_le_one H B))
      (hasSum_probDkStar_one (p := p) (k := k) A).summable
  rw [probDelta0K_def, probDelta0K_def, ← (hs G G').tsum_mul_left, ← (hs G' G).tsum_mul_left]
  refine tsum_congr fun H ↦ ?_
  calc
    mu0 p G * (probDkStar p k G H * probDk p k H G') =
        (mu0 p G * probDkStar p k G H) * probDk p k H G' := by ring
    _ = (muk p k H * probDk p k H G) * probDk p k H G' := by rw [kgeneralselfadjtheorem]
    _ = probDk p k H G * (muk p k H * probDk p k H G') := by ring
    _ = probDk p k H G * (mu0 p G' * probDkStar p k G' H) := by rw [kgeneralselfadjtheorem]
    _ = mu0 p G' * (probDkStar p k G' H * probDk p k H G) := by ring

/-- Rank-$1$ detailed balance $\mu_0(G) \Delta_0(G, G') = \mu_0(G') \Delta_0(G', G)$. -/
theorem probDelta0_reversible {p : ℕ} [Fact p.Prime] (G G' : X0 p) :
    mu0 p G * probDelta0 p G G' = mu0 p G' * probDelta0 p G' G := by
  simp only [probDelta0_apply]; exact probDelta0K_reversible G G'

/-- Row-sum normalization $\sum_{G' \in X_0} \Delta_0^{\mathbb{Z}_p^k}(G, G') = 1$. -/
theorem hasSum_probDelta0K_one {p k : ℕ} [Fact p.Prime] (G : X0 p) :
    HasSum (probDelta0K p k G) 1 := by
  let g : Xk p k × X0 p → ℝ := fun q ↦ probDkStar p k G q.1 * probDk p k q.1 q.2
  have hg_nn : 0 ≤ g := fun q ↦ mul_nonneg (probDkStar_nonneg G q.1) (probDk_nonneg q.1 q.2)
  have hrow : ∀ H : Xk p k, HasSum (fun G' ↦ g (H, G')) (probDkStar p k G H) := fun H ↦ by
    simpa only [g, mul_one] using (hasSum_probDk_one H).mul_left (probDkStar p k G H)
  have hg_sum : Summable g := (summable_prod_of_nonneg hg_nn).mpr
    ⟨fun H ↦ (hrow H).summable,
      (hasSum_probDkStar_one (p := p) (k := k) G).summable.congr fun H ↦ (hrow H).tsum_eq.symm⟩
  have hg_swap : Summable (fun q : X0 p × Xk p k ↦ g (q.2, q.1)) :=
    ((Equiv.prodComm (X0 p) (Xk p k)).summable_iff).mpr hg_sum
  refine ((((summable_prod_of_nonneg fun q ↦ hg_nn (q.2, q.1)).mp hg_swap).2).congr fun G' ↦
    (probDelta0K_def p k G G').symm).hasSum_iff.mpr ?_
  calc
    (∑' G' : X0 p, probDelta0K p k G G') =
        ∑' G' : X0 p, ∑' H : Xk p k, g (H, G') := tsum_congr fun G' ↦ probDelta0K_def p k G G'
    _ = ∑' q : X0 p × Xk p k, g (q.2, q.1) :=
      (hg_swap.tsum_prod' (((summable_prod_of_nonneg fun q ↦ hg_nn (q.2, q.1)).mp hg_swap).1)).symm
    _ = ∑' q : Xk p k × X0 p, g q := (Equiv.prodComm (X0 p) (Xk p k)).tsum_eq g
    _ = ∑' H : Xk p k, ∑' G' : X0 p, g (H, G') := hg_sum.tsum_prod' fun H ↦ (hrow H).summable
    _ = ∑' H : Xk p k, probDkStar p k G H := tsum_congr fun H ↦ (hrow H).tsum_eq
    _ = 1 := (hasSum_probDkStar_one (p := p) (k := k) G).tsum_eq

/-- Rank-$1$ row-sum normalization $\sum_{G' \in X_0} \Delta_0(G, G') = 1$. -/
theorem hasSum_probDelta0_one {p : ℕ} [Fact p.Prime] (G : X0 p) : HasSum (probDelta0 p G) 1 := by
  rw [probDelta0_def]; exact hasSum_probDelta0K_one G

/-- Upper bound `probDelta0K p k G G' ≤ 1`. -/
theorem probDelta0K_le_one {p k : ℕ} [Fact p.Prime] (G G' : X0 p) :
    probDelta0K p k G G' ≤ 1 := by
  have hs := hasSum_probDelta0K_one (p := p) (k := k) G
  have hle := hs.summable.le_tsum G' (fun x _ ↦ probDelta0K_nonneg G x)
  rwa [hs.tsum_eq] at hle

/-- Upper bound `probDelta0 p G G' ≤ 1`. -/
theorem probDelta0_le_one {p : ℕ} [Fact p.Prime] (G G' : X0 p) :
    probDelta0 p G G' ≤ 1 := by
  rw [probDelta0_apply]; exact probDelta0K_le_one G G'

end DetailedBalance

/-! ### 4. Weighted Bipartite Graph Realization on `X0 p ⊕ Xk p k` -/

section WeightedBipartiteGraph

/-- The rank-$k$ bipartite Markov chain $(d^{*k}, d^k)$ on $X_0 \oplus X_k$ is reversible with
respect to $(\mu_0, \mu_k)$ (Section 2.3.2 & Section 2.5). -/
theorem bipartiteSumReversible_dk_dkStar (p k : ℕ) [Fact p.Prime] (x y : X0 p ⊕ Xk p k) :
    bipartiteSumWeight (mu0 p) (muk p k) x *
        bipartiteSumTransProb (probDkStar p k) (probDk p k) x y =
      bipartiteSumWeight (mu0 p) (muk p k) y *
        bipartiteSumTransProb (probDkStar p k) (probDk p k) y x :=
  (bipartiteSumReversible_iff (mu0 p) (muk p k) (probDkStar p k) (probDk p k)).mpr
    (fun G H ↦ kgeneralselfadjtheorem G H) x y

/-- The rank-$1$ bipartite Markov chain $(d^*, d)$ on $X_0 \oplus X_1$ is reversible with respect
to $(\mu_0, \mu_1)$ (`cor:weightedgraph`, L1905 / L2237). -/
theorem bipartiteSumReversible_d_dStar (p : ℕ) [Fact p.Prime] (x y : X0 p ⊕ Xk p 1) :
    bipartiteSumWeight (mu0 p) (muk p 1) x *
        bipartiteSumTransProb (probDStar p) (probD p) x y =
      bipartiteSumWeight (mu0 p) (muk p 1) y *
        bipartiteSumTransProb (probDStar p) (probD p) y x :=
  (bipartiteSumReversible_iff (mu0 p) (muk p 1) (probDStar p) (probD p)).mpr
    (fun G H ↦ generalselfadjtheorem G H) x y

/-- Exact edge-weight identity (`\label{cor:weightedgraph}`, L2287 / L2694): the symmetric edge
weight between $G \in X_0$ and $H \in X_k$ equals the sum of $c_0 / (|\mathrm{Aut}(q)| |G|^k)$
over all isomorphism classes of short exact sequences $0 \to \mathbb{Z}_p^k \to \mathrm{GroupK}\,H
\to \mathrm{Group0}\,G \to 0$. -/
theorem bipartiteEdgeWeight_eq_sum_orbits {p k : ℕ} [Fact p.Prime] (G : X0 p) (H : Xk p k) :
    bipartiteSumWeight (mu0 p) (muk p k) (Sum.inl G) *
        bipartiteSumTransProb (probDkStar p k) (probDk p k) (Sum.inl G) (Sum.inr H) =
      ∑ q : Quotient (extOrbitSetoid p k G H),
        c0 p / ((Nat.card (ShortExactAuto q.out.1.shortExact) : ℝ) *
          (Nat.card (Group0 G) : ℝ) ^ k) := by
  simp only [bipartiteSumWeight_inl, bipartiteSumTransProb_inl_inr]
  have h := thm_exactseq_measure G H
  rw [← h.2.1]
  exact Finset.sum_congr rfl fun q _ ↦ (h.1 q).2

end WeightedBipartiteGraph

end Papers.arxiv_2408_06492
