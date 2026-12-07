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

public import Papers.arxiv_2406_14513.Section2Iso
public import PaperLib.GroupTheory.Abelianization.TorsionDuality
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

/-!
# Section 3 (Part 1): Species and Primitive Idempotents of $B_{\mathbb{K}}^A(G)$

Formalizes the first half of Section 3 of Benjamín García and Alberto G. Raggi-Cárdenas,
*On fibered Burnside rings, fiber change maps and cyclic fiber groups* (`arXiv:2406.14513`,
lines 236–281):

1. **Dual subcharacters $\mathcal{D}_G^A$**: pairs $(H, \Phi)$ with $H \le G$ and
   $\Phi : \mathrm{Hom}(H, A) \to^* \mathbb{K}^\times$ (`DualSubcharacter`), $G$-conjugation,
   stabilizers $N_G(H, \Phi)$, and orbit quotient $G \backslash \mathcal{D}_G^A$
   (`DualSubcharacterOrbit`).
2. **Species $s^{G,A}_{H,\Phi}$**: truncation $\pi_H : B_R^A(H) \to_R R\,\mathrm{Hom}(H, A)$
   (`truncHomMap`), species `speciesAlgHom` (and `speciesRingHom` on $B^A(G)$), basis evaluation,
   $G$-conjugation invariance, and compatibility `speciesAlgHom_eq_comp_trunc_res` with
   $\Phi \circ \pi_H \circ \mathrm{res}^G_H$.
3. **Boltje–Yılmaz Theorem 3.1 (`boltjeYilmaz_speciesAlgEquiv`)**: for $A_{\mathrm{exp}(G)}$ finite
   and $\mathrm{char}(\mathbb{K}) = 0$ with enough $\mathrm{exp}(A_{\mathrm{exp}(G)})$-th roots of
   unity, $s^{G,A} : B_{\mathbb{K}}^A(G) \xrightarrow{\sim} \prod_{o \in G \backslash
   \mathcal{D}_G^A} \mathbb{K}$ is a $\mathbb{K}$-algebra isomorphism (`exists_speciesAlgHom`,
   `speciesAlgHom_eq_iff`).
4. **Primitive idempotents, Boltje–Yılmaz Theorem 3.2, and Remark 3.3**: idempotents
   $e^{G,A}_{H,\Phi}$ (`primitiveIdempotent`), orthogonality (`speciesAlgHom_primitiveIdempotent`),
   orthogonal-filtered expansion `primitiveIdempotent_eq_sum_perp` (Theorem 3.2), and unfiltered
   expansion `primitiveIdempotent_eq_sum` (Remark 3.3).

## Main declarations

- `DualSubcharacter`, `DualSubcharacter.stabilizer`, `DualSubcharacterOrbit`
- `truncHomMap`, `speciesAlgHom`, `speciesRingHom`, `speciesAlgHom_basis`,
  `speciesAlgHom_conj`, `speciesAlgHom_eq_comp_trunc_res`
- `boltjeYilmaz_speciesAlgEquiv`, `speciesAlgEquiv`, `exists_speciesAlgHom`,
  `speciesAlgHom_eq_iff`
- `primitiveIdempotent`, `speciesAlgHom_primitiveIdempotent`, `primitiveIdempotent_eq_sum_perp`,
  `primitiveIdempotent_eq_sum`

## Source correspondence

- `main.tex` (`\S 3`, lines 236–281):
  - `DualSubcharacter`, `DualSubcharacterOrbit`: $\mathcal{D}_G^A$, $N_G(H, \Phi)$,
    $G \backslash \mathcal{D}_G^A$.
  - `truncHomMap`, `speciesAlgHom`, `speciesRingHom`, `speciesAlgHom_basis`,
    `speciesAlgHom_conj`, `speciesAlgHom_eq_comp_trunc_res`: $\pi_H$ and $s^{G,A}_{H,\Phi}$.
  - `boltjeYilmaz_speciesAlgEquiv`, `exists_speciesAlgHom`, `speciesAlgHom_eq_iff`: Theorem 3.1.
  - `primitiveIdempotent`, `speciesAlgHom_primitiveIdempotent`,
    `primitiveIdempotent_eq_sum_perp`: Theorem 3.2 (`\thlabel{BolYilIds}`).
  - `primitiveIdempotent_eq_sum`: Remark 3.3.

## Formalization Notes

- In `main.tex` (`\S 3`, line 246), $s^{G,A}_{H,\Phi}([K,\phi]_G)$
  prints $\Phi(({}^g\phi|_H)^{-1})$ with an inverse on ${}^g\phi|_H$, whereas line 240
  ($\Phi \circ \pi_H \circ \mathrm{res}^G_H$), Theorem 3.2 (line 266, which carries
  $\Phi(\phi^{-1})$), Remark 3.3 (line 278), line 283 ($\mathrm{ev}_h(\phi) = \phi(h)$), and the
  proof of Proposition 4.7 (line 416) use $\Phi({}^g\phi|_H)$ without inversion so that
  $s^{G,A}_{H,\Phi} = \Phi \circ \pi_H \circ \mathrm{res}^G_H$ and
  $s^{G,A}_{H,\Phi}(e^{G,A}_{H,\Phi}) = 1$. `speciesAlgHom_basis` and
  `speciesAlgHom_eq_comp_trunc_res` formalize the consistent formula $\Phi({}^g\phi|_H)$; see
  `speciesRingHom_inv_formula_counterexample` and `speciesRingHom_inv_formula_nonvacuous` in
  `Papers.arxiv_2406_14513.Section4Biset` and `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Pointwise BigOperators

universe u v w

namespace Papers.arxiv_2406_14513

open RepresentationTheory

/-! ### 1. Dual Subcharacters $\mathcal{D}_G^A$ and Conjugation Orbits -/

/-- A dual subcharacter $(H, \Phi) \in \mathcal{D}_G^A$, consisting of a subgroup $H \le G$ and a
character $\Phi : \mathrm{Hom}(H, A) \to^* K^\times$. -/
structure DualSubcharacter (G : Type u) (A : Type v) (K : Type w)
    [Group G] [CommGroup A] [CommMonoid K] where
  /-- The underlying subgroup $H \le G$. -/
  subgroup : Subgroup G
  /-- The dual character $\Phi : \mathrm{Hom}(H, A) \to^* K^\times$. -/
  hom : (subgroup →* A) →* Kˣ

section DualSubcharacterDef

variable {G : Type u} {A : Type v} {K : Type w} [Group G] [CommGroup A] [CommMonoid K]

/-- Conjugation isomorphism $(H \to^* A) \simeq^* (g H g^{-1} \to^* A)$ sending
$\varphi \mapsto {}^g\varphi$. -/
def conjHomMulEquiv (g : G) (H : Subgroup G) :
    (H →* A) ≃* ((MulAut.conj g • H : Subgroup G) →* A) where
  toFun := Subcharacter.conjHom g
  invFun ψ :=
    { toFun := fun h ↦ ψ ⟨g * h.1 * g⁻¹,
        Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by simp [mul_assoc])⟩
      map_one' := (congrArg ψ (Subtype.ext (by simp))).trans (map_one ψ)
      map_mul' := fun x y ↦
        (congrArg ψ (Subtype.ext (by simp only [Subgroup.coe_mul]; group))).trans (map_mul ψ _ _) }
  left_inv φ := by ext ⟨h, hh⟩; exact congrArg φ (Subtype.ext (by group))
  right_inv ψ := by ext ⟨x, hx⟩; exact congrArg ψ (Subtype.ext (by group))
  map_mul' := Subcharacter.conjHom_mul_hom g

@[simp] lemma conjHomMulEquiv_apply (g : G) (H : Subgroup G) (φ : H →* A) :
    conjHomMulEquiv g H φ = Subcharacter.conjHom g φ := rfl

@[simp] lemma conjHomMulEquiv_symm_apply (g : G) (H : Subgroup G)
    (ψ : (MulAut.conj g • H : Subgroup G) →* A) (h : H) :
    (conjHomMulEquiv g H).symm ψ h = ψ ⟨g * h.1 * g⁻¹,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by simp [mul_assoc])⟩ := rfl

namespace DualSubcharacter

/-- Extensionality for `DualSubcharacter`. -/
lemma ext {p q : DualSubcharacter G A K} (hsub : p.subgroup = q.subgroup)
    (hhom : ∀ (ψ : p.subgroup →* A) (ψ' : q.subgroup →* A),
      (∀ (x : G) (hp : x ∈ p.subgroup) (hq : x ∈ q.subgroup), ψ ⟨x, hp⟩ = ψ' ⟨x, hq⟩) →
      p.hom ψ = q.hom ψ') : p = q := by
  rcases p with ⟨H₁, Φ₁⟩; rcases q with ⟨H₂, Φ₂⟩; dsimp only at hsub hhom; subst hsub; congr 1
  ext ψ; exact Units.ext_iff.mp (hhom ψ ψ fun _ _ _ ↦ rfl)

/-- Extensionality characterization for `DualSubcharacter`. -/
lemma eq_iff {p q : DualSubcharacter G A K} :
    p = q ↔ p.subgroup = q.subgroup ∧
      ∀ (ψ : p.subgroup →* A) (ψ' : q.subgroup →* A),
        (∀ (x : G) (hp : x ∈ p.subgroup) (hq : x ∈ q.subgroup), ψ ⟨x, hp⟩ = ψ' ⟨x, hq⟩) →
        p.hom ψ = q.hom ψ' :=
  ⟨fun h ↦ h ▸ ⟨rfl, fun _ _ h' ↦ congrArg _ (MonoidHom.ext fun ⟨x, hx⟩ ↦ h' x hx hx)⟩,
   fun ⟨h1, h2⟩ ↦ ext h1 h2⟩

/-- Left conjugation action of $G$ on `DualSubcharacter G A K`:
$g \cdot (H, \Phi) = (g H g^{-1}, {}^g\Phi)$ where $({}^g\Phi)(\psi) = \Phi({}^{g^{-1}}\psi)$. -/
instance instMulAction : MulAction G (DualSubcharacter G A K) where
  smul g p :=
    ⟨MulAut.conj g • p.subgroup, p.hom.comp (conjHomMulEquiv g p.subgroup).symm.toMonoidHom⟩
  one_smul p := by
    refine ext (by change MulAut.conj (1 : G) • p.subgroup = p.subgroup; simp) fun ψ ψ' h ↦
      congrArg p.hom <| MonoidHom.ext fun ⟨x, hx⟩ ↦
        (h (1 * x * 1⁻¹) _ (by simpa using hx)).trans (congrArg ψ' (Subtype.ext (by simp)))
  mul_smul g₁ g₂ p := by
    refine ext (by
        change MulAut.conj (g₁ * g₂) • p.subgroup = MulAut.conj g₁ • (MulAut.conj g₂ • p.subgroup)
        rw [map_mul, mul_smul]) fun ψ ψ' h ↦ congrArg p.hom <| MonoidHom.ext fun ⟨x, hx⟩ ↦ ?_
    refine (h ((g₁ * g₂) * x * (g₁ * g₂)⁻¹)
      (Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by simpa [mul_assoc] using hx))
      (by change _ ∈ MulAut.conj g₁ • (MulAut.conj g₂ • p.subgroup)
          rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
            Subgroup.mem_pointwise_smul_iff_inv_smul_mem]; simpa [mul_assoc] using hx)).trans ?_
    exact congrArg ψ' (Subtype.ext (by group))

/-- Unfolding lemma for scalar multiplication on `DualSubcharacter G A K`. -/
lemma smul_def (g : G) (p : DualSubcharacter G A K) : g • p =
    ⟨MulAut.conj g • p.subgroup, p.hom.comp (conjHomMulEquiv g p.subgroup).symm.toMonoidHom⟩ := rfl

/-- The subgroup of $g \cdot (H, \Phi)$ is $g H g^{-1}$. -/
@[simp, grind =] lemma smul_subgroup (g : G) (p : DualSubcharacter G A K) :
    (g • p).subgroup = MulAut.conj g • p.subgroup := rfl

/-- Evaluating $(g \cdot p).\mathrm{hom}$ at $\psi : g H g^{-1} \to^* A$. -/
lemma smul_hom_apply (g : G) (p : DualSubcharacter G A K)
    (ψ : (MulAut.conj g • p.subgroup : Subgroup G) →* A) :
    (g • p).hom ψ = p.hom ((conjHomMulEquiv g p.subgroup).symm ψ) := rfl

/-- Evaluating $(g \cdot p).\mathrm{hom}$ at ${}^g\varphi$ recovers $p.\mathrm{hom}(\varphi)$. -/
lemma smul_hom_conjHom (g : G) (p : DualSubcharacter G A K) (φ : p.subgroup →* A) :
    (g • p).hom (Subcharacter.conjHom g φ) = p.hom φ :=
  congrArg p.hom ((conjHomMulEquiv g p.subgroup).symm_apply_apply φ)

/-- The stabilizer $N_G(H, \Phi) = \{g \in G \mid g \cdot (H, \Phi) = (H, \Phi)\}$. -/
def stabilizer (p : DualSubcharacter G A K) : Subgroup G := MulAction.stabilizer G p

/-- Unfolding lemma for `DualSubcharacter.stabilizer`. -/
lemma stabilizer_def (p : DualSubcharacter G A K) : p.stabilizer = MulAction.stabilizer G p := rfl

/-- Membership in `DualSubcharacter.stabilizer p` holds iff $g \cdot p = p$. -/
@[simp, grind =] lemma mem_stabilizer_iff {p : DualSubcharacter G A K} {g : G} :
    g ∈ p.stabilizer ↔ g • p = p := Iff.rfl

/-- Every element of $H$ stabilizes $(H, \Phi)$: $H \le N_G(H, \Phi)$. -/
lemma subgroup_le_stabilizer (p : DualSubcharacter G A K) : p.subgroup ≤ p.stabilizer := by
  intro h hh; refine ext ?_ fun ψ ψ' hψ ↦ congrArg p.hom (MonoidHom.ext fun ⟨x, hx⟩ ↦ ?_)
  · ext y; change y ∈ MulAut.conj h • p.subgroup ↔ y ∈ p.subgroup
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]; refine ⟨fun hy ↦ ?_, fun hy ↦ by
      simpa [mul_assoc] using p.subgroup.mul_mem (p.subgroup.mul_mem (p.subgroup.inv_mem hh) hy) hh⟩
    have hy_eq : y = h * (h⁻¹ * y * h) * h⁻¹ := by group
    rw [hy_eq]; exact p.subgroup.mul_mem
      (p.subgroup.mul_mem hh (by simpa [mul_assoc] using hy)) (p.subgroup.inv_mem hh)
  · have hmem : h * x * h⁻¹ ∈ p.subgroup :=
      p.subgroup.mul_mem (p.subgroup.mul_mem hh hx) (p.subgroup.inv_mem hh)
    refine (hψ (h * x * h⁻¹) _ hmem).trans ?_
    have heq : (⟨h * x * h⁻¹, hmem⟩ : p.subgroup) = ⟨h, hh⟩ * ⟨x, hx⟩ * ⟨h, hh⟩⁻¹ := by ext; rfl
    rw [heq, map_mul, map_mul, map_inv]; exact mul_inv_cancel_comm _ _

/-- Every element stabilizing $(H, \Phi)$ normalizes $H$: $N_G(H, \Phi) \le N_G(H)$. -/
lemma stabilizer_le_normalizer (p : DualSubcharacter G A K) :
    p.stabilizer ≤ Subgroup.normalizer (p.subgroup : Set G) := by
  intro g hg; have hsub : MulAut.conj g • p.subgroup = p.subgroup := congrArg subgroup hg
  rw [Subgroup.mem_normalizer_iff]; intro x
  have hmem : g * x * g⁻¹ ∈ MulAut.conj g • p.subgroup ↔ x ∈ p.subgroup := by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
    change (MulAut.conj g⁻¹) (g * x * g⁻¹) ∈ p.subgroup ↔ _
    simp only [MulAut.conj_apply, inv_inv]; group
  rw [← hmem, hsub]

end DualSubcharacter
end DualSubcharacterDef

/-- The $G$-conjugation equivalence setoid on `DualSubcharacter G A K`. -/
def DualSubcharacter.dualSubcharacterSetoid (G : Type u) (A : Type v) (K : Type w)
    [Group G] [CommGroup A] [CommMonoid K] : Setoid (DualSubcharacter G A K) :=
  MulAction.orbitRel G (DualSubcharacter G A K)

/-- Unfolding lemma for `DualSubcharacter.dualSubcharacterSetoid`. -/
lemma DualSubcharacter.dualSubcharacterSetoid_def (G : Type u) (A : Type v) (K : Type w)
    [Group G] [CommGroup A] [CommMonoid K] :
    DualSubcharacter.dualSubcharacterSetoid G A K =
      MulAction.orbitRel G (DualSubcharacter G A K) := rfl

/-- The orbit quotient $G \backslash \mathcal{D}_G^A$ of $G$-conjugacy classes of dual
subcharacters. -/
def DualSubcharacterOrbit (G : Type u) (A : Type v) (K : Type w)
    [Group G] [CommGroup A] [CommMonoid K] : Type _ :=
  Quotient (DualSubcharacter.dualSubcharacterSetoid G A K)

section DualSubcharacterOrbitDef

variable {G : Type u} {A : Type v} {K : Type w} [Group G] [CommGroup A] [CommMonoid K]

namespace DualSubcharacterOrbit

/-- Quotient projection sending $(H, \Phi)$ to its orbit $[H, \Phi]_G$. -/
def mk (p : DualSubcharacter G A K) : DualSubcharacterOrbit G A K :=
  Quotient.mk (DualSubcharacter.dualSubcharacterSetoid G A K) p

/-- Unfolding lemma for `DualSubcharacterOrbit.mk`. -/
lemma mk_def (p : DualSubcharacter G A K) :
    mk p = Quotient.mk (DualSubcharacter.dualSubcharacterSetoid G A K) p := rfl

/-- Quotient induction principle for `DualSubcharacterOrbit G A K`. -/
@[elab_as_elim] lemma ind {motive : DualSubcharacterOrbit G A K → Prop}
    (h : ∀ p : DualSubcharacter G A K, motive (mk p)) (o : DualSubcharacterOrbit G A K) :
    motive o := Quotient.ind h o

/-- Two dual subcharacters represent the same orbit iff some $g \in G$ conjugates one to the
other. -/
@[simp, grind =] lemma mk_eq_mk_iff {p q : DualSubcharacter G A K} :
    mk p = mk q ↔ ∃ g : G, g • p = q :=
  (Quotient.eq (r := DualSubcharacter.dualSubcharacterSetoid G A K)).trans <|
    MulAction.orbitRel_apply.trans
      ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg]; exact inv_smul_smul g q⟩,
       fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg]; exact inv_smul_smul g p⟩⟩

/-- The orbit of the chosen representative `o.out` equals `o`. -/
@[simp] lemma mk_out (o : DualSubcharacterOrbit G A K) : mk o.out = o := Quotient.out_eq o

/-- Conjugating a dual subcharacter by $g \in G$ preserves its orbit class. -/
@[simp, grind =] lemma conj_smul_mk (g : G) (p : DualSubcharacter G A K) : mk (g • p) = mk p :=
  mk_eq_mk_iff.mpr ⟨g⁻¹, inv_smul_smul g p⟩

/-- Conjugacy-invariant stabilizer order $\lvert N_G(H, \Phi) \rvert$ of $[H, \Phi]_G$. -/
noncomputable def stabilizerCard (o : DualSubcharacterOrbit G A K) : ℕ :=
  Quotient.lift (s := DualSubcharacter.dualSubcharacterSetoid G A K)
    (fun p : DualSubcharacter G A K ↦ Nat.card p.stabilizer) (fun _ q h ↦ by
      rcases MulAction.orbitRel_apply.mp h with ⟨g, rfl⟩
      exact (Subgroup.IsConjugate.card_eq ⟨g, (MulAction.stabilizer_smul_eq g q).symm⟩).symm) o

/-- Evaluating `DualSubcharacterOrbit.stabilizerCard` at `[p]_G` gives `Nat.card p.stabilizer`. -/
@[simp, grind =] lemma stabilizerCard_mk (p : DualSubcharacter G A K) :
    (mk p).stabilizerCard = Nat.card p.stabilizer := rfl

/-- Conjugacy-invariant subgroup order $\lvert H \rvert$ of $[H, \Phi]_G$. -/
noncomputable def subgroupCard (o : DualSubcharacterOrbit G A K) : ℕ :=
  Quotient.lift (s := DualSubcharacter.dualSubcharacterSetoid G A K)
    (fun p : DualSubcharacter G A K ↦ Nat.card p.subgroup) (fun _ q h ↦ by
      rcases MulAction.orbitRel_apply.mp h with ⟨g, rfl⟩
      exact (Subgroup.IsConjugate.card_eq ⟨g, (DualSubcharacter.smul_subgroup g q).symm⟩).symm) o

/-- Evaluating `DualSubcharacterOrbit.subgroupCard` at `[p]_G` gives `Nat.card p.subgroup`. -/
@[simp, grind =] lemma subgroupCard_mk (p : DualSubcharacter G A K) :
    (mk p).subgroupCard = Nat.card p.subgroup := rfl

end DualSubcharacterOrbit
end DualSubcharacterOrbitDef

/-! ### 2. Truncation Map $\pi_H$, Species $s^{G,A}_{H,\Phi}$, and Restriction Compatibility -/

section SpeciesDef

variable (R : Type*) (H : Type u) (A : Type v) [CommRing R] [Group H] [CommGroup A]

/-- Basis image of $\pi_H : B_R^A(H) \to_R R\,\mathrm{Hom}(H, A)$ on $o \in H \backslash
\mathcal{M}_H^A$, sending $[H, \phi]_H \mapsto \phi$ and $[K, \phi]_H \mapsto 0$ for $K < H$. -/
noncomputable def truncHomBasis (o : SubcharacterOrbit H A) : MonoidAlgebra R (H →* A) :=
  let _ := Classical.decEq (Subgroup H)
  if htop : o.out.subgroup = ⊤ then
    MonoidAlgebra.single
      ((o.out.hom.comp (MulEquiv.subgroupCongr htop).symm.toMonoidHom).comp
        Subgroup.topEquiv.symm.toMonoidHom) 1
  else 0

private lemma sum_support_eq_of_subset {R₀ M : Type*} [CommRing R₀] [AddCommMonoid M] [Module R₀ M]
    (a : FiberedBurnsideAlgebra R₀ H A) {s : Finset (SubcharacterOrbit H A)}
    (hs : a.support ⊆ s) (f : SubcharacterOrbit H A → M) :
    ∑ o ∈ s, a.coeff o • f o = ∑ o ∈ a.support, a.coeff o • f o :=
  (Finset.sum_subset hs fun o _ hnot ↦ by
    rw [not_not.mp (mt FiberedBurnsideAlgebra.mem_support_iff.mpr hnot), zero_smul]).symm

/-- The truncation linear map $\pi_H : B_R^A(H) \to_R R\,\mathrm{Hom}(H, A)$ mapping $[K, \phi]_H$
to $\phi$ if $K = H$ and to $0$ otherwise. -/
noncomputable def truncHomMap : FiberedBurnsideAlgebra R H A →ₗ[R] MonoidAlgebra R (H →* A) where
  toFun a := ∑ o ∈ a.support, a.coeff o • truncHomBasis R H A o
  map_add' a b := by
    classical
    have hab : (a + b).support ⊆ a.support ∪ b.support := fun o ho ↦ by
      rw [FiberedBurnsideAlgebra.mem_support_iff, FiberedBurnsideAlgebra.coeff_add] at ho
      by_cases h1 : a.coeff o = 0
      · rw [h1, zero_add] at ho
        exact Finset.mem_union.mpr (Or.inr (FiberedBurnsideAlgebra.mem_support_iff.mpr ho))
      · exact Finset.mem_union.mpr (Or.inl (FiberedBurnsideAlgebra.mem_support_iff.mpr h1))
    rw [← sum_support_eq_of_subset H A a Finset.subset_union_left,
      ← sum_support_eq_of_subset H A b Finset.subset_union_right,
      ← sum_support_eq_of_subset H A (a + b) hab, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun o _ ↦ by rw [FiberedBurnsideAlgebra.coeff_add, add_smul]
  map_smul' r a := by
    classical
    simp only [RingHom.id_apply]
    have hra : (r • a).support ⊆ a.support := fun o ho ↦ by
      rw [FiberedBurnsideAlgebra.mem_support_iff, FiberedBurnsideAlgebra.coeff_smul] at ho
      exact FiberedBurnsideAlgebra.mem_support_iff.mpr (right_ne_zero_of_mul ho)
    rw [← sum_support_eq_of_subset H A (r • a) hra, Finset.smul_sum]
    exact Finset.sum_congr rfl fun o _ ↦ by rw [FiberedBurnsideAlgebra.coeff_smul, mul_smul]

private lemma truncHomMap_basis (o : SubcharacterOrbit H A) :
    truncHomMap R H A (FiberedBurnsideAlgebra.basis o) = truncHomBasis R H A o := by
  classical
  have hsub : (FiberedBurnsideAlgebra.basis (R := R) o).support ⊆ {o} := fun o' ho' ↦ by
    rw [FiberedBurnsideAlgebra.mem_support_iff] at ho'; rw [Finset.mem_singleton]
    by_contra hne; exact ho' (FiberedBurnsideAlgebra.coeff_basis_of_ne (Ne.symm hne))
  change ∑ o' ∈ (FiberedBurnsideAlgebra.basis (R := R) o).support,
    (FiberedBurnsideAlgebra.basis (R := R) o).coeff o' • truncHomBasis R H A o' = _
  rw [← sum_support_eq_of_subset H A (FiberedBurnsideAlgebra.basis (R := R) o) hsub,
    Finset.sum_singleton, FiberedBurnsideAlgebra.coeff_basis_self, one_smul]

/-- Evaluating `truncHomMap` on `[⊤, φ]_H` yields `MonoidAlgebra.single φ 1`. -/
@[simp] theorem truncHomMap_basis_top (φ : H →* A) :
    truncHomMap R H A (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk
        ⟨(⊤ : Subgroup H), φ.comp ↑(Subgroup.topEquiv : (⊤ : Subgroup H) ≃* H)⟩)) =
      MonoidAlgebra.single φ 1 := by
  classical
  set o : SubcharacterOrbit H A := SubcharacterOrbit.mk
    ⟨(⊤ : Subgroup H), φ.comp ↑(Subgroup.topEquiv : (⊤ : Subgroup H) ≃* H)⟩
  have hout : o.out = ⟨(⊤ : Subgroup H),
      φ.comp ↑(Subgroup.topEquiv : (⊤ : Subgroup H) ≃* H)⟩ := by
    obtain ⟨h, hh⟩ := SubcharacterOrbit.mk_eq_mk_iff.mp (SubcharacterOrbit.mk_out o)
    rw [eq_inv_smul_iff.mpr hh]; refine Subcharacter.ext (by simp) fun x hx1 hx2 ↦ ?_
    exact Subcharacter.conjHom_triv_apply (Subgroup.mem_top h⁻¹)
      (φ.comp ↑(Subgroup.topEquiv : (⊤ : Subgroup H) ≃* H)) x hx1 hx2
  rw [truncHomMap_basis, truncHomBasis]
  generalize ho : o.out = q at hout ⊢; subst hout; simp only [↓reduceDIte]; congr 1

/-- Evaluating `truncHomMap` on `[K, φ]_H` with $K \ne \top$ gives $0$. -/
theorem truncHomMap_basis_of_ne_top {K : Subgroup H} (hK : K ≠ ⊤) (φ : K →* A) :
    truncHomMap R H A (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk ⟨K, φ⟩)) = 0 := by
  classical
  set o : SubcharacterOrbit H A := SubcharacterOrbit.mk ⟨K, φ⟩
  have hne : o.out.subgroup ≠ ⊤ := fun htop ↦ by
    obtain ⟨h, hh⟩ := SubcharacterOrbit.mk_eq_mk_iff.mp (SubcharacterOrbit.mk_out o)
    have hsub : MulAut.conj h • (⊤ : Subgroup H) = K := htop ▸ congrArg Subcharacter.subgroup hh
    apply hK; rw [← hsub]; simp
  rw [truncHomMap_basis, truncHomBasis]; simp only [hne, ↓reduceDIte]

end SpeciesDef
section SpeciesAlgHomDef

variable (R : Type*) (G : Type u) (A : Type v) [CommRing R] [Group G] [Finite G] [CommGroup A]

/-- Evaluation $R$-algebra homomorphism $\widetilde{B_R^A}(G) \to_{R\text{-alg}} R$ at
$p = (H, \Phi)$, projecting to the $H$-coordinate and extending $\Phi$ linearly. -/
noncomputable def ghostSpeciesAlgHom (p : DualSubcharacter G A R) : GhostRing R G A →ₐ[R] R :=
  (MonoidAlgebra.lift R R (p.subgroup →* A) ((Units.coeHom R).comp p.hom)).comp
    ((Pi.evalAlgHom R (fun H : Subgroup G ↦ MonoidAlgebra R (H →* A)) p.subgroup).comp
      (GhostRing R G A).val)

omit [Finite G] in
/-- Evaluating `ghostSpeciesAlgHom R G A p` on `y : GhostRing R G A`. -/
lemma ghostSpeciesAlgHom_apply (p : DualSubcharacter G A R) (y : GhostRing R G A) :
    ghostSpeciesAlgHom R G A p y =
      (MonoidAlgebra.lift R R (p.subgroup →* A) ((Units.coeHom R).comp p.hom)) (y.1 p.subgroup) :=
  rfl

/-- The species $R$-algebra homomorphism $s^{G,A}_{H,\Phi} : B_R^A(G) \to_{R\text{-alg}} R$
associated to $p = (H, \Phi) \in \mathcal{D}_G^A$. -/
noncomputable def speciesAlgHom (p : DualSubcharacter G A R) :
    FiberedBurnsideAlgebra R G A →ₐ[R] R := (ghostSpeciesAlgHom R G A p).comp (markAlgHom R G A)

/-- Unfolding lemma for `speciesAlgHom`. -/
lemma speciesAlgHom_def (p : DualSubcharacter G A R) :
    speciesAlgHom R G A p = (ghostSpeciesAlgHom R G A p).comp (markAlgHom R G A) := rfl

/-- Evaluating `speciesAlgHom R G A p` via `ghostSpeciesAlgHom` and `markAlgHom`. -/
lemma speciesAlgHom_apply (p : DualSubcharacter G A R) (x : FiberedBurnsideAlgebra R G A) :
    speciesAlgHom R G A p x = ghostSpeciesAlgHom R G A p (markAlgHom R G A x) := rfl

variable {R G A}

omit [Finite G] in
lemma lift_mapDomain_conjHom {H : Subgroup G} (g : G)
    (Ψ : ((MulAut.conj g • H : Subgroup G) →* A) →* Rˣ) (f : MonoidAlgebra R (H →* A)) :
    (MonoidAlgebra.lift R R ((MulAut.conj g • H : Subgroup G) →* A) ((Units.coeHom R).comp Ψ))
      (MonoidAlgebra.mapDomain (Subcharacter.conjHom g) f) =
    (MonoidAlgebra.lift R R (H →* A)
      ((Units.coeHom R).comp (Ψ.comp (conjHomMulEquiv g H).toMonoidHom))) f := by
  induction f using MonoidAlgebra.induction_on with
  | of φ =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, MonoidAlgebra.lift_single,
      MonoidAlgebra.lift_single, one_smul, one_smul]; rfl
  | add f₁ f₂ ih₁ ih₂ => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, ih₁, ih₂]
  | smul r f' ih => rw [MonoidAlgebra.mapDomain_smul, map_smul, map_smul, ih]

omit [Finite G] in
private lemma conjHom_restrict_eq_of_mem_left {H K : Subgroup G} {φ : K →* A}
    {g₁ g₂ : G} (hrel : g₁⁻¹ * g₂ ∈ K) (h1 : H ≤ MulAut.conj g₁ • K)
    (h2 : H ≤ MulAut.conj g₂ • K) :
    (Subcharacter.conjHom g₁ φ).comp (Subgroup.inclusion h1) =
      (Subcharacter.conjHom g₂ φ).comp (Subgroup.inclusion h2) := by
  ext ⟨x, hx⟩; simp only [MonoidHom.comp_apply, Subgroup.coe_inclusion, Subcharacter.conjHom_apply]
  have h12 : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
  have h2x : g₂⁻¹ * x * g₂ ∈ K := Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp (h2 hx)
  have hmem : (g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * x * g₁) * (g₁⁻¹ * g₂) ∈ K := by
    convert h2x using 1; rw [h12]; group
  have htriv := Subcharacter.conjHom_triv_apply hrel φ (g₁⁻¹ * x * g₁)
    (Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr hmem)
    (Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp (h1 hx))
  simp only [Subcharacter.conjHom_apply] at htriv
  refine htriv.symm.trans (congrArg φ (Subtype.ext ?_))
  change (g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * x * g₁) * (g₁⁻¹ * g₂) = g₂⁻¹ * x * g₂; rw [h12]; group

omit [Finite G] in
private lemma le_conj_of_doubleCoset {H K : Subgroup G} {g₁ g₂ : G}
    (hrel : DoubleCoset.setoid (H : Set G) K g₁ g₂) (h1 : H ≤ MulAut.conj g₁ • K) :
    H ≤ MulAut.conj g₂ • K := by
  obtain ⟨h, hh, k, hk, rfl⟩ := DoubleCoset.rel_iff.mp hrel
  intro x hx; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  have hx1 : g₁⁻¹ * (h⁻¹ * x * h) * g₁ ∈ K := Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp
    (h1 (H.mul_mem (H.mul_mem (H.inv_mem hh) hx) hh))
  have heq : (h * g₁ * k)⁻¹ * x * (h * g₁ * k) = k⁻¹ * (g₁⁻¹ * (h⁻¹ * x * h) * g₁) * k := by group
  change (h * g₁ * k)⁻¹ * x * (h * g₁ * k) ∈ K; rw [heq]
  exact K.mul_mem (K.mul_mem (K.inv_mem hk) hx1) hk

/-- Left-coset summand $\Phi({}^g\phi|_H)$ (if $H \le {}^g K$, else $0$) for $c = gK \in G/K$. -/
noncomputable def cosetSpeciesTerm (p : DualSubcharacter G A R) (q : Subcharacter G A)
    (c : G ⧸ q.subgroup) : R :=
  (MonoidAlgebra.lift R R (p.subgroup →* A) ((Units.coeHom R).comp p.hom))
    (cosetMarkTerm (R := R) q p.subgroup c)

omit [Finite G] in
/-- Evaluating `cosetSpeciesTerm` on `QuotientGroup.mk g`. -/
@[simp] lemma cosetSpeciesTerm_mk (p : DualSubcharacter G A R) (q : Subcharacter G A) (g : G) :
    cosetSpeciesTerm p q (QuotientGroup.mk g) =
      let _ := Classical.decPred fun x : G ↦ p.subgroup ≤ MulAut.conj x • q.subgroup
      if h : p.subgroup ≤ MulAut.conj g • q.subgroup then
        ((p.hom ((Subcharacter.conjHom g q.hom).comp (Subgroup.inclusion h)) : Rˣ) : R)
      else 0 := by
  classical
  dsimp only [cosetSpeciesTerm]; rw [cosetMarkTerm_mk]; dsimp only
  split_ifs with h
  · rw [MonoidAlgebra.lift_single, one_smul]; rfl
  · rw [map_zero]

/-- Basis evaluation formula for `speciesAlgHom`:
$s^{G,A}_{H,\Phi}([K, \phi]_G) = \sum_{gK \in G/K,\, H \le {}^g K} \Phi({}^g\phi|_H)$. -/
theorem speciesAlgHom_basis (p : DualSubcharacter G A R) (q : Subcharacter G A) :
    speciesAlgHom R G A p (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q)) =
      let _ := Fintype.ofFinite (G ⧸ q.subgroup)
      ∑ c : G ⧸ q.subgroup, cosetSpeciesTerm p q c := by
  let _ := Fintype.ofFinite (G ⧸ q.subgroup)
  rw [speciesAlgHom, AlgHom.comp_apply, markAlgHom_basis]
  change (MonoidAlgebra.lift R R (p.subgroup →* A) ((Units.coeHom R).comp p.hom))
      (orbitMark (R := R) (SubcharacterOrbit.mk q) p.subgroup) = _
  rw [orbitMark_mk, pairMark_def, map_sum]; rfl

omit [Finite G] in
private lemma ghostSpeciesAlgHom_conj_aux (g : G) (H : Subgroup G)
    (Φ : (H →* A) →* Rˣ) (x : GhostRing R G A) :
    (MonoidAlgebra.lift R R ((MulAut.conj g • H : Subgroup G) →* A)
      ((Units.coeHom R).comp (Φ.comp (conjHomMulEquiv g H).symm.toMonoidHom)))
      (x.1 (MulAut.conj g • H)) =
    (MonoidAlgebra.lift R R (H →* A) ((Units.coeHom R).comp Φ)) (x.1 H) := by
  rw [x.2 g H, lift_mapDomain_conjHom]; congr 1; congr 1; ext φ
  exact congrArg Units.val (congrArg Φ ((conjHomMulEquiv g H).symm_apply_apply φ))

/-- $G$-conjugation invariance of species: $s^{G,A}_{g \cdot (H, \Phi)} = s^{G,A}_{H, \Phi}$. -/
@[simp] theorem speciesAlgHom_conj (g : G) (p : DualSubcharacter G A R) :
    speciesAlgHom R G A (g • p) = speciesAlgHom R G A p := by
  ext a; rw [speciesAlgHom, AlgHom.comp_apply, ghostSpeciesAlgHom, DualSubcharacter.smul_def]
  exact ghostSpeciesAlgHom_conj_aux g p.subgroup p.hom (markAlgHom R G A a)

end SpeciesAlgHomDef

section SpeciesRingHomDef

variable (K : Type*) (G : Type u) (A : Type v) [CommRing K] [Group G] [Finite G] [CommGroup A]

/-- Canonical scalar-extension ring homomorphism $B^A(G) \to B_K^A(G)$. -/
noncomputable def fiberedBurnsideRingCastHom :
    FiberedBurnsideRing G A →+* FiberedBurnsideAlgebra K G A where
  toFun a := ⟨a.toFinsupp.mapRange (Int.castRingHom K) (map_zero (Int.castRingHom K))⟩
  map_one' := by
    classical
    refine FiberedBurnsideAlgebra.ext_coeff fun o ↦ ?_
    change ((1 : FiberedBurnsideRing G A).coeff o : K) =
      (1 : FiberedBurnsideAlgebra K G A).coeff o
    simp only [FiberedBurnsideAlgebra.one_def, FiberedBurnsideAlgebra.coeff_basis]
    split_ifs <;> simp
  map_zero' := FiberedBurnsideAlgebra.ext_coeff fun _ ↦ Int.cast_zero
  map_add' a b := FiberedBurnsideAlgebra.ext_coeff fun o ↦ by
    change ((a + b).coeff o : K) = (a.coeff o : K) + (b.coeff o : K)
    rw [FiberedBurnsideAlgebra.coeff_add, Int.cast_add]
  map_mul' a b := by
    classical
    let fCast (x : FiberedBurnsideRing G A) : FiberedBurnsideAlgebra K G A :=
      ⟨x.toFinsupp.mapRange (Int.castRingHom K) (map_zero (Int.castRingHom K))⟩
    refine FiberedBurnsideAlgebra.ext_coeff fun o ↦ ?_
    change ((a * b).coeff o : K) = (fCast a * fCast b).coeff o
    conv_lhs => rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a,
      ← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis b, Finset.sum_mul]
    conv_rhs => rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis (fCast a),
      ← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis (fCast b), Finset.sum_mul]
    have hsub : ∀ x : FiberedBurnsideRing G A, (fCast x).support ⊆ x.support := fun x o' ho' ↦ by
      rw [FiberedBurnsideAlgebra.mem_support_iff] at ho' ⊢; intro h0; apply ho'
      change (x.coeff o' : K) = 0; rw [h0, Int.cast_zero]
    simp_rw [smul_mul_assoc]
    rw [← sum_support_eq_of_subset G A (fCast a) (hsub a),
      ← sum_support_eq_of_subset G A (fCast b) (hsub b)]
    simp only [Finset.mul_sum, mul_smul_comm, FiberedBurnsideAlgebra.basis_mul_basis,
      FiberedBurnsideAlgebra.coeff_sum, FiberedBurnsideAlgebra.coeff_smul,
      Int.cast_sum, Int.cast_mul]
    exact Finset.sum_congr rfl fun o₁ _ ↦ Finset.sum_congr rfl fun o₂ _ ↦ by
      rw [coeff_basisMul_cast (R := ℤ), coeff_basisMul_cast (R := K)]; norm_cast; push_cast; rfl

/-- The species ring homomorphism $s^{G,A}_{H,\Phi} : B^A(G) \to K$ on the integral fibered
Burnside ring $B^A(G)$. -/
noncomputable def speciesRingHom (p : DualSubcharacter G A K) : FiberedBurnsideRing G A →+* K :=
  (speciesAlgHom K G A p).toRingHom.comp (fiberedBurnsideRingCastHom K G A)

/-- Unfolding lemma for `speciesRingHom`. -/
lemma speciesRingHom_def (p : DualSubcharacter G A K) :
    speciesRingHom K G A p =
      (speciesAlgHom K G A p).toRingHom.comp (fiberedBurnsideRingCastHom K G A) := rfl

/-- Evaluating `speciesRingHom` via `speciesAlgHom` and `fiberedBurnsideRingCastHom`. -/
lemma speciesRingHom_apply (p : DualSubcharacter G A K) (x : FiberedBurnsideRing G A) :
    speciesRingHom K G A p x = speciesAlgHom K G A p (fiberedBurnsideRingCastHom K G A x) := rfl

variable {K G A}

/-- Evaluating `speciesRingHom` on a standard basis element `[q]_G`. -/
@[simp] theorem speciesRingHom_basis (p : DualSubcharacter G A K) (q : Subcharacter G A) :
    speciesRingHom K G A p (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q)) =
      speciesAlgHom K G A p (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q)) := by
  suffices hcast : fiberedBurnsideRingCastHom K G A
      (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q)) =
      FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q) by
    change speciesAlgHom K G A p (fiberedBurnsideRingCastHom K G A _) = _; rw [hcast]
  classical
  refine FiberedBurnsideAlgebra.ext_coeff fun o ↦ ?_
  change ((FiberedBurnsideAlgebra.basis (R := ℤ) (SubcharacterOrbit.mk q)).coeff o : K) =
    (FiberedBurnsideAlgebra.basis (R := K) (SubcharacterOrbit.mk q)).coeff o
  simp only [FiberedBurnsideAlgebra.coeff_basis]; split_ifs <;> simp

/-- $G$-conjugation invariance of `speciesRingHom`:
$s^{G,A}_{g \cdot (H, \Phi)} = s^{G,A}_{H, \Phi}$ on $B^A(G)$. -/
@[simp] theorem speciesRingHom_conj (g : G) (p : DualSubcharacter G A K) :
    speciesRingHom K G A (g • p) = speciesRingHom K G A p := by
  ext a; exact DFunLike.congr_fun (speciesAlgHom_conj g p) (fiberedBurnsideRingCastHom K G A a)
end SpeciesRingHomDef
section SpeciesResCompat

variable (R : Type*) {G : Type u} {A : Type v} [CommRing R] [Group G] [Finite G] [CommGroup A]

/-- Double-coset restriction of a subcharacter $q = (K, \phi)$ of $G$ to a subgroup $H \le G$:
$\mathrm{res}^G_H([K, \phi]_G) = \sum_{g \in [H \backslash G / K]}
[H \cap {}^g K, ({}^g\phi)|_{H \cap {}^g K}]_H \in B_R^A(H)$. -/
noncomputable def resBasis (H : Subgroup G) (q : Subcharacter G A) :
    FiberedBurnsideAlgebra R H A :=
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (H : Set G) q.subgroup)
  ∑ d : DoubleCoset.Quotient (H : Set G) q.subgroup,
    FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk
      ⟨(MulAut.conj d.out • q.subgroup).subgroupOf H,
        (Subcharacter.conjHom d.out q.hom).comp
          { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }⟩)

variable {R}

private lemma sum_dite_eq_sum_filter {R₀ ι : Type*} [CommRing R₀] [Fintype ι]
    (P : ι → Prop) [DecidablePred P] (f : ∀ i, P i → R₀) :
    (∑ i : ι, if h : P i then f i h else 0) =
      ∑ i ∈ Finset.univ.filter P, if h : P i then f i h else 0 := by
  classical
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases h : P i <;> simp [h]

/-- **Diagram compatibility of species**: on every basis element $[K, \phi]_G$,
$s^{G,A}_{H,\Phi}([K, \phi]_G)$ agrees with $\Phi(\pi_H(\mathrm{res}^G_H([K, \phi]_G)))$. -/
theorem speciesAlgHom_eq_comp_trunc_res (p : DualSubcharacter G A R) (q : Subcharacter G A) :
    speciesAlgHom R G A p (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q)) =
      (MonoidAlgebra.lift R R (p.subgroup →* A) ((Units.coeHom R).comp p.hom))
        (truncHomMap R p.subgroup A (resBasis R p.subgroup q)) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ q.subgroup)
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (p.subgroup : Set G) q.subgroup)
  rw [speciesAlgHom_basis, resBasis, map_sum, map_sum]
  have hterm : ∀ d : DoubleCoset.Quotient (p.subgroup : Set G) q.subgroup,
      (MonoidAlgebra.lift R R (p.subgroup →* A) ((Units.coeHom R).comp p.hom))
        (truncHomMap R p.subgroup A
          (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk
            ⟨(MulAut.conj d.out • q.subgroup).subgroupOf p.subgroup,
              (Subcharacter.conjHom d.out q.hom).comp
                { toFun := fun x ↦ ⟨x.1.1, x.2⟩,
                  map_one' := rfl, map_mul' := fun _ _ ↦ rfl }⟩))) =
        if h : p.subgroup ≤ MulAut.conj d.out • q.subgroup then
          ((p.hom ((Subcharacter.conjHom d.out q.hom).comp (Subgroup.inclusion h)) : Rˣ) : R)
        else 0 := fun d ↦ by
    by_cases h : p.subgroup ≤ MulAut.conj d.out • q.subgroup
    · simp only [h, ↓reduceDIte]
      set ψ : p.subgroup →* A := (Subcharacter.conjHom d.out q.hom).comp (Subgroup.inclusion h)
      have hsubchar : (⟨(MulAut.conj d.out • q.subgroup).subgroupOf p.subgroup,
            (Subcharacter.conjHom d.out q.hom).comp
              { toFun := fun x ↦ ⟨x.1.1, x.2⟩,
                map_one' := rfl, map_mul' := fun _ _ ↦ rfl }⟩ : Subcharacter p.subgroup A) =
          ⟨(⊤ : Subgroup p.subgroup),
            ψ.comp ↑(Subgroup.topEquiv : (⊤ : Subgroup p.subgroup) ≃* p.subgroup)⟩ :=
        Subcharacter.ext (Subgroup.subgroupOf_eq_top.mpr h) fun _ _ _ ↦
          congrArg (Subcharacter.conjHom d.out q.hom) (Subtype.ext rfl)
      rw [hsubchar, truncHomMap_basis_top, MonoidAlgebra.lift_single, one_smul]; rfl
    · simp only [h, ↓reduceDIte]
      rw [truncHomMap_basis_of_ne_top R p.subgroup A (mt Subgroup.subgroupOf_eq_top.mp h), map_zero]
  have hcoset : ∀ c : G ⧸ q.subgroup, cosetSpeciesTerm p q c =
      if h : p.subgroup ≤ MulAut.conj c.out • q.subgroup then
        ((p.hom ((Subcharacter.conjHom c.out q.hom).comp (Subgroup.inclusion h)) : Rˣ) : R)
      else 0 := fun c ↦ by conv_lhs => rw [← c.out_eq', cosetSpeciesTerm_mk]
  rw [Finset.sum_congr rfl fun d _ ↦ hterm d, Finset.sum_congr rfl fun c _ ↦ hcoset c,
    sum_dite_eq_sum_filter, sum_dite_eq_sum_filter]
  refine Finset.sum_bij (fun c _ ↦ DoubleCoset.mk p.subgroup q.subgroup c.out)
    (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_conj_of_doubleCoset
      (DoubleCoset.rel_iff.mpr
        (DoubleCoset.eq.mp (Quotient.out_eq (DoubleCoset.mk p.subgroup q.subgroup c.out)))).symm
      (Finset.mem_filter.mp hc).2⟩)
    (fun c₁ hc₁ c₂ _ heq ↦ by
      obtain ⟨h, hh, k, hk, hrel⟩ := DoubleCoset.eq.mp heq
      rw [← c₁.out_eq', ← c₂.out_eq', QuotientGroup.eq]
      rw [show c₁.out⁻¹ * c₂.out = (c₁.out⁻¹ * h * c₁.out) * k by rw [hrel]; group]
      exact q.subgroup.mul_mem
        (Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp ((Finset.mem_filter.mp hc₁).2 hh)) hk)
    (fun d hd ↦ by
      let g₀ := (QuotientGroup.mk d.out : G ⧸ q.subgroup).out
      have hrel := QuotientGroup.eq.mp (QuotientGroup.mk d.out : G ⧸ q.subgroup).out_eq'
      have hdc : DoubleCoset.setoid (p.subgroup : Set G) q.subgroup g₀ d.out :=
        DoubleCoset.rel_iff.mpr ⟨1, p.subgroup.one_mem, g₀⁻¹ * d.out, hrel, by dsimp [g₀]; group⟩
      exact ⟨QuotientGroup.mk d.out, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        le_conj_of_doubleCoset hdc.symm (Finset.mem_filter.mp hd).2⟩,
        (DoubleCoset.eq.mpr ⟨1, p.subgroup.one_mem, g₀⁻¹ * d.out, hrel,
          by dsimp [g₀]; group⟩).trans (Quotient.out_eq d)⟩)
    (fun c hc ↦ by
      set d := DoubleCoset.mk p.subgroup q.subgroup c.out
      have hdc : DoubleCoset.setoid (p.subgroup : Set G) q.subgroup c.out d.out :=
        (DoubleCoset.rel_iff.mpr (DoubleCoset.eq.mp (Quotient.out_eq d))).symm
      have hd : p.subgroup ≤ MulAut.conj d.out • q.subgroup :=
        le_conj_of_doubleCoset hdc (Finset.mem_filter.mp hc).2
      simp only [hd, (Finset.mem_filter.mp hc).2, ↓reduceDIte]
      obtain ⟨h, hh, k, hk, hrel⟩ := DoubleCoset.rel_iff.mp hdc
      have hrel_q : c.out⁻¹ * d.out ∈ q.subgroup := by
        rw [show c.out⁻¹ * d.out = (c.out⁻¹ * h * c.out) * k by rw [hrel]; group]
        exact q.subgroup.mul_mem
          (Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp ((Finset.mem_filter.mp hc).2 hh)) hk
      congr 1; exact congrArg p.hom (conjHom_restrict_eq_of_mem_left hrel_q
        (Finset.mem_filter.mp hc).2 hd))

end SpeciesResCompat

/-! ### 3. Torsion Finiteness and Fiberwise Fourier Transform -/

section TorsionAndFourier

variable {G : Type u} {A : Type v} [Group G] [Finite G] [CommGroup A]

/-- Every homomorphism $H \to^* A$ from a subgroup $H \le G$ lands in $A_{\mathrm{exp}(G)}$. -/
noncomputable def monoidHomSubgroupEquivNTorsion (H : Subgroup G) :
    (H →* A) ≃* (H →* ↥(Subgroup.nTorsion A (Monoid.exponent G))) where
  toFun φ := φ.codRestrict _ fun h ↦ by
    rw [Subgroup.mem_nTorsion_iff, ← map_pow]
    have hpow : h ^ Monoid.exponent G = 1 := by ext; simp [Monoid.pow_exponent_eq_one]
    rw [hpow, map_one]
  invFun ψ := (Subgroup.nTorsion A (Monoid.exponent G)).subtype.comp ψ
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- When $A_{\mathrm{exp}(G)}$ is finite, $\mathrm{Hom}(H, A)$ is finite for every $H \le G$. -/
lemma finite_monoidHom_subgroup [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    (H : Subgroup G) : Finite (H →* A) :=
  have _ : Finite (H →* ↥(Subgroup.nTorsion A (Monoid.exponent G))) :=
    Finite.of_injective (DFunLike.coe : (H →* _) → _) DFunLike.coe_injective
  Finite.of_equiv (H →* ↥(Subgroup.nTorsion A (Monoid.exponent G)))
    (monoidHomSubgroupEquivNTorsion H).symm.toEquiv

omit [Finite G] in
/-- The exponent of $\mathrm{Hom}(H, A)$ divides $\mathrm{exp}(A_{\mathrm{exp}(G)})$. -/
lemma exponent_monoidHom_subgroup_dvd (H : Subgroup G) :
    Monoid.exponent (H →* A) ∣ Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)) :=
  Monoid.exponent_dvd_of_forall_pow_eq_one fun φ ↦ MonoidHom.ext fun h ↦
    congrArg Subtype.val (Monoid.pow_exponent_eq_one (monoidHomSubgroupEquivNTorsion H φ h))

omit [Finite G] in
/-- When $K$ has enough $\mathrm{exp}(A_{\mathrm{exp}(G)})$-th roots of unity, $K$ has enough
$\mathrm{exp}(\mathrm{Hom}(H, A))$-th roots of unity for every $H \le G$. -/
lemma hasEnoughRootsOfUnity_monoidHom_subgroup (K : Type*) [Field K]
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))]
    (H : Subgroup G) : HasEnoughRootsOfUnity K (Monoid.exponent (H →* A)) :=
  have _ : NeZero (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G))) :=
    ⟨Monoid.ExponentExists.of_finite.exponent_pos.ne'⟩
  HasEnoughRootsOfUnity.of_dvd K (exponent_monoidHom_subgroup_dvd H)

/-- Finiteness of $\mathrm{Hom}(\mathrm{Hom}(H, A), K^\times)$ for every $H \le G$. -/
lemma finite_dualHom_subgroup (K : Type*) [Field K]
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))] (H : Subgroup G) :
    Finite ((H →* A) →* Kˣ) := by
  let _ : Finite (H →* A) := finite_monoidHom_subgroup H; infer_instance

/-- Finiteness of $\mathcal{D}_G^A$ when $A_{\mathrm{exp}(G)}$ is finite. -/
lemma finite_dualSubcharacter (K : Type*) [Field K]
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))] : Finite (DualSubcharacter G A K) := by
  let _ : ∀ H : Subgroup G, Finite ((H →* A) →* Kˣ) := finite_dualHom_subgroup K
  refine Finite.of_injective
    (fun p : DualSubcharacter G A K ↦ (⟨p.subgroup, p.hom⟩ : Σ H : Subgroup G, (H →* A) →* Kˣ))
    fun p q h ↦ ?_; rcases p with ⟨H₁, Φ₁⟩; rcases q with ⟨H₂, Φ₂⟩; cases h; rfl

/-- Finiteness of $G \backslash \mathcal{D}_G^A$ when $A_{\mathrm{exp}(G)}$ is finite. -/
lemma finite_dualSubcharacterOrbit (K : Type*) [Field K]
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))] :
    Finite (DualSubcharacterOrbit G A K) :=
  have := finite_dualSubcharacter (G := G) (A := A) K
  Finite.of_surjective DualSubcharacterOrbit.mk Quotient.mk_surjective

section SingleLayerFourier

variable (K : Type*) (Γ : Type*) [Field K] [CharZero K] [CommGroup Γ] [Finite Γ]
  [HasEnoughRootsOfUnity K (Monoid.exponent Γ)]

/-- Forward Fourier transform $K[\Gamma] \to_{K\text{-alg}} (\mathrm{Hom}(\Gamma, K^\times) \to K)$
on a finite abelian group $\Gamma$. -/
noncomputable def fourierLayerAlgHom : MonoidAlgebra K Γ →ₐ[K] ((Γ →* Kˣ) → K) :=
  AlgHom.pi fun Φ : Γ →* Kˣ ↦ MonoidAlgebra.lift K K Γ ((Units.coeHom K).comp Φ)

/-- Inverse Fourier transform $(\mathrm{Hom}(\Gamma, K^\times) \to K) \to K[\Gamma]$
on a finite abelian group $\Gamma$. -/
noncomputable def fourierLayerInv (u : (Γ →* Kˣ) → K) : MonoidAlgebra K Γ :=
  let _ := Fintype.ofFinite Γ; let _ : Fintype (Γ →* Kˣ) := Fintype.ofFinite _
  ((Nat.card Γ : K))⁻¹ •
    ∑ φ : Γ, (∑ Φ : Γ →* Kˣ, u Φ * (((Φ φ)⁻¹ : Kˣ) : K)) • MonoidAlgebra.single φ 1

/-- **Single-layer Fourier isomorphism**: $K[\Gamma] \simeq_{K\text{-alg}}
(\mathrm{Hom}(\Gamma, K^\times) \to K)$ for any finite abelian group $\Gamma$ when $K$ has
characteristic zero and enough $\mathrm{exp}(\Gamma)$-th roots of unity. -/
noncomputable def fourierLayerAlgEquiv : MonoidAlgebra K Γ ≃ₐ[K] ((Γ →* Kˣ) → K) := by
  classical
  let _ := Fintype.ofFinite Γ; let _ : Fintype (Γ →* Kˣ) := Fintype.ofFinite _
  have hcard_ne : (Nat.card Γ : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hright : Function.RightInverse (fourierLayerInv K Γ) (fourierLayerAlgHom K Γ) := by
    intro u; ext Φ₀
    simp only [fourierLayerAlgHom, fourierLayerInv, AlgHom.pi_apply, map_smul, map_sum,
      MonoidAlgebra.lift_single, MonoidHom.comp_apply, Units.coeHom_apply, smul_eq_mul, one_mul]
    have hswap : (∑ φ : Γ, (∑ Φ : Γ →* Kˣ, u Φ * (((Φ φ)⁻¹ : Kˣ) : K)) * ((Φ₀ φ : Kˣ) : K)) =
        ∑ Φ : Γ →* Kˣ, u Φ * ∑ φ : Γ, (((Φ⁻¹ * Φ₀) φ : Kˣ) : K) := by
      simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Φ _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun φ _ ↦ by simp [MonoidHom.mul_apply, MonoidHom.inv_apply]
    have horth : ∀ Φ : Γ →* Kˣ,
        (∑ φ : Γ, (((Φ⁻¹ * Φ₀) φ : Kˣ) : K)) = if Φ = Φ₀ then (Nat.card Γ : K) else 0 := fun Φ ↦ by
      by_cases hΦ : Φ = Φ₀
      · subst hΦ; simp [Nat.card_eq_fintype_card]
      · simp only [hΦ, ↓reduceIte]
        exact sum_hom_units_eq_zero ((Units.coeHom K).comp (Φ⁻¹ * Φ₀)) fun h1 ↦ hΦ <|
          inv_mul_eq_one.mp (MonoidHom.ext fun φ ↦ Units.ext (DFunLike.congr_fun h1 φ))
    rw [hswap]; simp_rw [horth]
    rw [Finset.sum_congr rfl fun Φ _ ↦ (by rw [mul_ite, mul_zero] :
          u Φ * (if Φ = Φ₀ then (Nat.card Γ : K) else 0) =
            if Φ = Φ₀ then u Φ * (Nat.card Γ : K) else 0),
      Finset.sum_ite_eq' Finset.univ Φ₀]
    simp only [Finset.mem_univ, ↓reduceIte]; rw [mul_comm (u Φ₀), inv_mul_cancel_left₀ hcard_ne]
  have hleft : Function.LeftInverse (fourierLayerInv K Γ) (fourierLayerAlgHom K Γ) := by
    intro f; ext φ₀
    have hlift_f : ∀ Φ : Γ →* Kˣ, MonoidAlgebra.lift K K Γ ((Units.coeHom K).comp Φ) f =
        ∑ φ ∈ f.coeff.support, f.coeff φ * ((Φ φ : Kˣ) : K) := fun Φ ↦ by
      conv_lhs => rw [← MonoidAlgebra.ofCoeff_coeff f, ← Finsupp.sum_single f.coeff,
        MonoidAlgebra.ofCoeff_finsuppSum, Finsupp.sum]
      simp only [map_sum, MonoidAlgebra.ofCoeff_single, MonoidAlgebra.lift_single,
        MonoidHom.comp_apply, Units.coeHom_apply, smul_eq_mul]
    change (Nat.card Γ : K)⁻¹ * ((∑ φ : Γ,
      (∑ Φ : Γ →* Kˣ, (MonoidAlgebra.lift K K Γ ((Units.coeHom K).comp Φ) f) *
        (((Φ φ)⁻¹ : Kˣ) : K)) • (MonoidAlgebra.single φ (1 : K))).coeff φ₀) = f.coeff φ₀
    rw [MonoidAlgebra.coeff_sum, Finset.sum_apply']
    simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.single, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq' Finset.univ φ₀, Finset.mem_univ, ↓reduceIte]
    simp_rw [hlift_f, Finset.sum_mul]; rw [Finset.sum_comm]
    have hcol : ∀ φ ∈ f.coeff.support,
        (∑ Φ : Γ →* Kˣ, (f.coeff φ * ((Φ φ : Kˣ) : K)) * (((Φ φ₀)⁻¹ : Kˣ) : K)) =
        f.coeff φ * if φ = φ₀ then (Nat.card Γ : K) else 0 := fun φ _ ↦ by
      rw [Finset.sum_congr rfl fun Φ _ ↦ (by ring :
            (f.coeff φ * ((Φ φ : Kˣ) : K)) * (((Φ φ₀)⁻¹ : Kˣ) : K) =
            f.coeff φ * ((((Φ φ₀)⁻¹ : Kˣ) : K) * ((Φ φ : Kˣ) : K))),
        ← Finset.mul_sum, CommGroup.sum_inv_mul_monoidHom_apply_eq_ite φ₀ φ]
    rw [Finset.sum_congr rfl hcol]; simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' f.coeff.support φ₀]
    split_ifs with hmem
    · rw [mul_comm (f.coeff φ₀), inv_mul_cancel_left₀ hcard_ne]
    · rw [mul_zero, Finsupp.notMem_support_iff.mp hmem]
  exact AlgEquiv.ofBijective (fourierLayerAlgHom K Γ)
    (Function.bijective_iff_has_inverse.mpr ⟨fourierLayerInv K Γ, hleft, hright⟩)

end SingleLayerFourier
end TorsionAndFourier

/-! ### 4. Boltje–Yılmaz Theorem 3.1 (`boltjeYilmaz_speciesAlgEquiv`) -/

section Theorem31

variable (K : Type*) (G : Type u) (A : Type v) [Field K] [CharZero K] [Group G] [Finite G]
  [CommGroup A]

/-- Evaluation $K$-algebra homomorphism $\widetilde{B_K^A}(G) \to_{K\text{-alg}}
(\mathrm{DualSubcharacterOrbit}\ G\ A\ K \to K)$ sending $x \mapsto (o \mapsto s^{G,A}_o(x))$. -/
noncomputable def ghostToSpeciesAlgHom : GhostRing K G A →ₐ[K] (DualSubcharacterOrbit G A K → K) :=
  AlgHom.pi fun o : DualSubcharacterOrbit G A K ↦ ghostSpeciesAlgHom K G A o.out

variable {K G A}

omit [CharZero K] [Finite G] in
lemma ghostSpeciesAlgHom_conj (g : G) (p : DualSubcharacter G A K) (x : GhostRing K G A) :
    ghostSpeciesAlgHom K G A (g • p) x = ghostSpeciesAlgHom K G A p x :=
  ghostSpeciesAlgHom_conj_aux g p.subgroup p.hom x

omit [CharZero K] [Finite G] in
@[simp] lemma ghostToSpeciesAlgHom_apply_mk (x : GhostRing K G A) (p : DualSubcharacter G A K) :
    ghostToSpeciesAlgHom K G A x (DualSubcharacterOrbit.mk p) =
      ghostSpeciesAlgHom K G A p x := by
  obtain ⟨g, hg⟩ := DualSubcharacterOrbit.mk_eq_mk_iff.mp
    (DualSubcharacterOrbit.mk_out (DualSubcharacterOrbit.mk p))
  calc ghostToSpeciesAlgHom K G A x (DualSubcharacterOrbit.mk p)
    _ = ghostSpeciesAlgHom K G A (DualSubcharacterOrbit.mk p).out x := rfl
    _ = ghostSpeciesAlgHom K G A (g • (DualSubcharacterOrbit.mk p).out) x :=
        (ghostSpeciesAlgHom_conj g _ x).symm
    _ = ghostSpeciesAlgHom K G A p x := by rw [hg]

variable (K G A)

/-- Ghost-to-species $K$-algebra isomorphism $\widetilde{B_K^A}(G) \simeq_{K\text{-alg}}
(\mathrm{DualSubcharacterOrbit}\ G\ A\ K \to K)$ via fiberwise Fourier transform. -/
noncomputable def ghostFourierAlgEquiv
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))] :
    GhostRing K G A ≃ₐ[K] (DualSubcharacterOrbit G A K → K) := by
  let _ (H : Subgroup G) : Finite (H →* A) := finite_monoidHom_subgroup H
  let _ (H : Subgroup G) : HasEnoughRootsOfUnity K (Monoid.exponent (H →* A)) :=
    hasEnoughRootsOfUnity_monoidHom_subgroup K H
  have hinj : Function.Injective (ghostToSpeciesAlgHom K G A) := by
    rw [injective_iff_map_eq_zero]; intro x hx; refine Subtype.ext (funext fun H ↦ ?_)
    have h0 : (0 : GhostRing K G A).1 H = 0 := rfl
    apply (fourierLayerAlgEquiv K (H →* A)).injective; rw [h0, map_zero]; ext Φ
    exact (ghostToSpeciesAlgHom_apply_mk x ⟨H, Φ⟩).symm.trans (congrFun hx _)
  have hsurj : Function.Surjective (ghostToSpeciesAlgHom K G A) := by
    intro v
    let f : ∀ H : Subgroup G, MonoidAlgebra K (H →* A) := fun H ↦
      (fourierLayerAlgEquiv K (H →* A)).symm fun Φ ↦ v (DualSubcharacterOrbit.mk ⟨H, Φ⟩)
    have hf : IsGhostInvariant K G A f := by
      intro g H
      apply (fourierLayerAlgEquiv K ((MulAut.conj g • H : Subgroup G) →* A)).injective; ext Ψ
      have hL : fourierLayerAlgHom K ((MulAut.conj g • H : Subgroup G) →* A)
          (f (MulAut.conj g • H)) Ψ = v (DualSubcharacterOrbit.mk ⟨MulAut.conj g • H, Ψ⟩) :=
        congrFun
          ((fourierLayerAlgEquiv K ((MulAut.conj g • H : Subgroup G) →* A)).apply_symm_apply _) Ψ
      have hR : fourierLayerAlgHom K ((MulAut.conj g • H : Subgroup G) →* A)
          (MonoidAlgebra.mapDomain (Subcharacter.conjHom g) (f H)) Ψ =
          v (DualSubcharacterOrbit.mk ⟨H, Ψ.comp (conjHomMulEquiv g H).toMonoidHom⟩) := by
        change MonoidAlgebra.lift K K ((MulAut.conj g • H : Subgroup G) →* A)
            ((Units.coeHom K).comp Ψ) (MonoidAlgebra.mapDomain (Subcharacter.conjHom g) (f H)) = _
        rw [lift_mapDomain_conjHom]
        exact congrFun ((fourierLayerAlgEquiv K (H →* A)).apply_symm_apply _)
          (Ψ.comp (conjHomMulEquiv g H).toMonoidHom)
      have hconj : g • (⟨H, Ψ.comp (conjHomMulEquiv g H).toMonoidHom⟩ : DualSubcharacter G A K) =
          ⟨MulAut.conj g • H, Ψ⟩ := by
        rw [DualSubcharacter.smul_def]; congr 1; ext ψ
        exact congrArg Units.val (congrArg Ψ ((conjHomMulEquiv g H).apply_symm_apply ψ))
      change fourierLayerAlgHom K ((MulAut.conj g • H : Subgroup G) →* A)
          (f (MulAut.conj g • H)) Ψ =
        fourierLayerAlgHom K ((MulAut.conj g • H : Subgroup G) →* A)
          (MonoidAlgebra.mapDomain (Subcharacter.conjHom g) (f H)) Ψ
      rw [hL, hR, ← hconj, DualSubcharacterOrbit.conj_smul_mk]
    refine ⟨⟨f, hf⟩, funext fun o ↦ ?_⟩; induction o using DualSubcharacterOrbit.ind with | h p =>
    rw [ghostToSpeciesAlgHom_apply_mk]
    exact congrFun ((fourierLayerAlgEquiv K (p.subgroup →* A)).apply_symm_apply _) p.hom
  exact AlgEquiv.ofBijective (ghostToSpeciesAlgHom K G A) ⟨hinj, hsurj⟩

/-- **Boltje–Yılmaz Theorem 3.1**: when $A_{\mathrm{exp}(G)}$ is finite and $\mathbb{K}$ is a
field of characteristic zero containing enough $\mathrm{exp}(A_{\mathrm{exp}(G)})$-th roots of
unity, $s^{G,A} : B_{\mathbb{K}}^A(G) \xrightarrow{\sim}
\prod_{[H,\Phi]_G \in G \backslash \mathcal{D}_G^A} \mathbb{K}$ sending
$x \mapsto (o \mapsto s^{G,A}_o(x))$ is a $\mathbb{K}$-algebra isomorphism. -/
noncomputable def boltjeYilmaz_speciesAlgEquiv
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))] :
    FiberedBurnsideAlgebra K G A ≃ₐ[K] (DualSubcharacterOrbit G A K → K) :=
  (markAlgEquiv K G A).trans (ghostFourierAlgEquiv K G A)

/-- Alias for `boltjeYilmaz_speciesAlgEquiv`. -/
noncomputable abbrev speciesAlgEquiv
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))] :
    FiberedBurnsideAlgebra K G A ≃ₐ[K] (DualSubcharacterOrbit G A K → K) :=
  boltjeYilmaz_speciesAlgEquiv K G A

variable {K G A}

/-- Evaluating `boltjeYilmaz_speciesAlgEquiv K G A x` at `DualSubcharacterOrbit.mk p` gives
`speciesAlgHom K G A p x`. -/
@[simp] theorem boltjeYilmaz_speciesAlgEquiv_apply_mk
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))]
    (x : FiberedBurnsideAlgebra K G A) (p : DualSubcharacter G A K) :
    boltjeYilmaz_speciesAlgEquiv K G A x (DualSubcharacterOrbit.mk p) =
      speciesAlgHom K G A p x := ghostToSpeciesAlgHom_apply_mk (markAlgHom K G A x) p

/-- **Boltje–Yılmaz Theorem 3.1 (orbit separation)**: two species $s^{G,A}_{H,\Phi}$ and
$s^{G,A}_{L,\Psi}$ coincide on $B_{\mathbb{K}}^A(G)$ if and only if $[H,\Phi]_G = [L,\Psi]_G$. -/
theorem speciesAlgHom_eq_iff
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))]
    (p q : DualSubcharacter G A K) :
    speciesAlgHom K G A p = speciesAlgHom K G A q ↔
      DualSubcharacterOrbit.mk p = DualSubcharacterOrbit.mk q := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    let δ : DualSubcharacterOrbit G A K → K :=
      fun o ↦ if o = DualSubcharacterOrbit.mk p then 1 else 0
    have happ := congrFun
      ((boltjeYilmaz_speciesAlgEquiv K G A).apply_symm_apply δ) (DualSubcharacterOrbit.mk p)
    have hapq := congrFun
      ((boltjeYilmaz_speciesAlgEquiv K G A).apply_symm_apply δ) (DualSubcharacterOrbit.mk q)
    rw [boltjeYilmaz_speciesAlgEquiv_apply_mk, h, ← boltjeYilmaz_speciesAlgEquiv_apply_mk] at happ
    rw [happ] at hapq; simp only [δ, ↓reduceIte, Ne.symm hne] at hapq; exact one_ne_zero hapq
  · obtain ⟨g, rfl⟩ := DualSubcharacterOrbit.mk_eq_mk_iff.mp h; exact (speciesAlgHom_conj g p).symm

/-- **Boltje–Yılmaz Theorem 3.1 (surjectivity onto $\mathbb{K}$-algebra characters)**: every
$\mathbb{K}$-algebra homomorphism $B_{\mathbb{K}}^A(G) \to_{\mathbb{K}\text{-alg}} \mathbb{K}$
equals $s^{G,A}_{H,\Phi}$ for some $(H, \Phi) \in \mathcal{D}_G^A$. -/
theorem exists_speciesAlgHom
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))]
    (s : FiberedBurnsideAlgebra K G A →ₐ[K] K) :
    ∃ p : DualSubcharacter G A K, s = speciesAlgHom K G A p := by
  classical
  let _ : Finite (DualSubcharacterOrbit G A K) := finite_dualSubcharacterOrbit K
  let _ : Fintype (DualSubcharacterOrbit G A K) := Fintype.ofFinite _
  let φ : (DualSubcharacterOrbit G A K → K) →ₐ[K] K :=
    s.comp (boltjeYilmaz_speciesAlgEquiv K G A).symm.toAlgHom
  let e : DualSubcharacterOrbit G A K → DualSubcharacterOrbit G A K → K :=
    fun o ↦ Pi.single o (1 : K)
  have hsum_φ : (∑ o : DualSubcharacterOrbit G A K, φ (e o)) = 1 := by
    rw [← map_sum]; convert map_one φ; ext o'; simp [e, Pi.single_apply]
  obtain ⟨o₀, ho₀⟩ : ∃ o : DualSubcharacterOrbit G A K, φ (e o) ≠ 0 := by
    by_contra hall; push Not at hall
    rw [Finset.sum_eq_zero fun o _ ↦ hall o] at hsum_φ; exact zero_ne_one hsum_φ
  have hsingle_idem : e o₀ * e o₀ = e o₀ := by
    ext o'; simp only [e, Pi.mul_apply, Pi.single_apply]; split_ifs <;> simp
  have hval_one : φ (e o₀) = 1 :=
    mul_left_cancel₀ ho₀ (by rw [← map_mul, hsingle_idem, mul_one])
  have hval_zero : ∀ o : DualSubcharacterOrbit G A K, o ≠ o₀ → φ (e o) = 0 := fun o ho ↦ by
    have hsingle_orth : e o₀ * e o = 0 := by
      ext o'; simp only [e, Pi.mul_apply, Pi.zero_apply, Pi.single_apply]
      split_ifs with h1 h2 <;> simp_all
    have hmul : φ (e o₀) * φ (e o) = 0 := by rw [← map_mul, hsingle_orth, map_zero]
    rwa [hval_one, one_mul] at hmul
  refine ⟨o₀.out, AlgHom.ext fun x ↦ ?_⟩
  have hx : s x = φ (boltjeYilmaz_speciesAlgEquiv K G A x) := by simp [φ]
  rw [hx, ← boltjeYilmaz_speciesAlgEquiv_apply_mk, DualSubcharacterOrbit.mk_out]
  set f := boltjeYilmaz_speciesAlgEquiv K G A x
  conv_lhs => rw [show f = ∑ o : DualSubcharacterOrbit G A K, f o • e o by
    ext o'; simp [e, Pi.single_apply]]
  rw [map_sum, Finset.sum_eq_single o₀]
  · simp [hval_one]
  · intro o _ ho; simp [hval_zero o ho]
  · intro hnot; exact absurd (Finset.mem_univ o₀) hnot

end Theorem31

/-! ### 5. Primitive Idempotents, Boltje–Yılmaz Theorem 3.2, and Remark 3.3 -/

section PrimitiveIdempotents

variable (K : Type*) (G : Type u) (A : Type v) [Field K] [CharZero K] [Group G] [Finite G]
  [CommGroup A] [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
  [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))]

/-- The primitive idempotent $e^{G,A}_{H,\Phi} \in B_{\mathbb{K}}^A(G)$ corresponding to
$p = (H, \Phi) \in \mathcal{D}_G^A$, defined as the preimage under $s^{G,A}$ of the indicator
function of $[H, \Phi]_G$. -/
noncomputable def primitiveIdempotent (p : DualSubcharacter G A K) :
    FiberedBurnsideAlgebra K G A :=
  let _ := Classical.decEq (DualSubcharacterOrbit G A K)
  (boltjeYilmaz_speciesAlgEquiv K G A).symm
    (fun o ↦ if o = DualSubcharacterOrbit.mk p then 1 else 0)

variable {K G A}

/-- $G$-conjugation invariance of primitive idempotents:
$e^{G,A}_{g \cdot (H, \Phi)} = e^{G,A}_{H, \Phi}$. -/
@[simp] theorem primitiveIdempotent_conj (g : G) (p : DualSubcharacter G A K) :
    primitiveIdempotent K G A (g • p) = primitiveIdempotent K G A p := by
  classical
  unfold primitiveIdempotent; simp only [DualSubcharacterOrbit.conj_smul_mk]

/-- **Characterizing property of primitive idempotents**:
$s^{G,A}_{L, \Psi}(e^{G,A}_{H, \Phi}) = 1$ if $[L, \Psi]_G = [H, \Phi]_G$ and $0$ otherwise. -/
@[simp] theorem speciesAlgHom_primitiveIdempotent [DecidableEq (DualSubcharacterOrbit G A K)]
    (q p : DualSubcharacter G A K) :
    speciesAlgHom K G A q (primitiveIdempotent K G A p) =
      if DualSubcharacterOrbit.mk q = DualSubcharacterOrbit.mk p then 1 else 0 := by
  rw [← boltjeYilmaz_speciesAlgEquiv_apply_mk]; unfold primitiveIdempotent
  convert congrFun ((boltjeYilmaz_speciesAlgEquiv K G A).apply_symm_apply
    (fun o ↦ if o = DualSubcharacterOrbit.mk p then (1 : K) else 0)) (DualSubcharacterOrbit.mk q)

/-- Orthogonality and idempotence: $e^{G,A}_{H,\Phi} \cdot e^{G,A}_{L,\Psi}$ equals
$e^{G,A}_{H,\Phi}$ if $[H,\Phi]_G = [L,\Psi]_G$ and $0$ otherwise. -/
theorem primitiveIdempotent_mul_primitiveIdempotent [DecidableEq (DualSubcharacterOrbit G A K)]
    (p q : DualSubcharacter G A K) :
    primitiveIdempotent K G A p * primitiveIdempotent K G A q =
      if DualSubcharacterOrbit.mk p = DualSubcharacterOrbit.mk q then
        primitiveIdempotent K G A p
      else 0 := by
  apply (boltjeYilmaz_speciesAlgEquiv K G A).injective; ext o
  induction o using DualSubcharacterOrbit.ind with | h r =>
  by_cases hpq : DualSubcharacterOrbit.mk p = DualSubcharacterOrbit.mk q
  · simp only [hpq, ↓reduceIte, map_mul, boltjeYilmaz_speciesAlgEquiv_apply_mk,
      speciesAlgHom_primitiveIdempotent]; split_ifs <;> simp
  · simp only [hpq, ↓reduceIte, map_mul, map_zero, boltjeYilmaz_speciesAlgEquiv_apply_mk,
      speciesAlgHom_primitiveIdempotent]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hpq
    all_goals simp

/-- Partition of unity: $\sum_{o \in G \backslash \mathcal{D}_G^A} e^{G,A}_o = 1$. -/
theorem sum_primitiveIdempotent_eq_one :
    let _ : Finite (DualSubcharacterOrbit G A K) := finite_dualSubcharacterOrbit K
    let _ := Fintype.ofFinite (DualSubcharacterOrbit G A K)
    ∑ o : DualSubcharacterOrbit G A K, primitiveIdempotent K G A o.out = 1 := by
  classical
  let _ : Finite (DualSubcharacterOrbit G A K) := finite_dualSubcharacterOrbit K
  let _ := Fintype.ofFinite (DualSubcharacterOrbit G A K)
  apply (boltjeYilmaz_speciesAlgEquiv K G A).injective; rw [map_sum, map_one]; ext o'
  induction o' using DualSubcharacterOrbit.ind with | h q =>
  rw [Finset.sum_apply, Pi.one_apply]
  simp [boltjeYilmaz_speciesAlgEquiv_apply_mk, speciesAlgHom_primitiveIdempotent, Finset.sum_ite_eq]

omit [CharZero K] [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
  [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))] in
private lemma card_subgroup_mul_speciesAlgHom_basis (q : DualSubcharacter G A K)
    (r : Subcharacter G A) :
    (Nat.card r.subgroup : K) *
      speciesAlgHom K G A q (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk r)) =
      let _ := Fintype.ofFinite G
      let _ := Classical.decPred fun g : G ↦ q.subgroup ≤ MulAut.conj g • r.subgroup
      ∑ g : G, if h : q.subgroup ≤ MulAut.conj g • r.subgroup then
        ((q.hom ((Subcharacter.conjHom g r.hom).comp (Subgroup.inclusion h)) : Kˣ) : K) else 0 := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite (G ⧸ r.subgroup)
  let _ := Fintype.ofFinite r.subgroup; rw [speciesAlgHom_basis, Finset.mul_sum]
  let f : G → K := fun g ↦ if h : q.subgroup ≤ MulAut.conj g • r.subgroup then
    ((q.hom ((Subcharacter.conjHom g r.hom).comp (Subgroup.inclusion h)) : Kˣ) : K) else 0
  have hf_right : ∀ (g : G) (u : r.subgroup), f (g * u.1) = f g := fun g u ↦ by
    dsimp only [f]
    have hu_eq : MulAut.conj u.1 • r.subgroup = r.subgroup := by
      ext x; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · rw [show x = u.1 * (u.1⁻¹ * x * u.1) * u.1⁻¹ by group]
        exact r.subgroup.mul_mem (r.subgroup.mul_mem u.2 hx) (r.subgroup.inv_mem u.2)
      · change u.1⁻¹ * x * u.1 ∈ r.subgroup
        exact r.subgroup.mul_mem (r.subgroup.mul_mem (r.subgroup.inv_mem u.2) hx) u.2
    have hconj : MulAut.conj (g * u.1) • r.subgroup = MulAut.conj g • r.subgroup := by
      rw [map_mul, mul_smul, hu_eq]
    by_cases h1 : q.subgroup ≤ MulAut.conj g • r.subgroup
    · have h2 : q.subgroup ≤ MulAut.conj (g * u.1) • r.subgroup := hconj ▸ h1
      simp only [h1, h2, ↓reduceDIte]; congr 2
      have hrel_u : (g * u.1)⁻¹ * g ∈ r.subgroup := by
        rw [show (g * u.1)⁻¹ * g = u.1⁻¹ by group]; exact r.subgroup.inv_mem u.2
      exact conjHom_restrict_eq_of_mem_left hrel_u h2 h1
    · have h2 : ¬ q.subgroup ≤ MulAut.conj (g * u.1) • r.subgroup := hconj ▸ h1
      simp only [h1, h2, ↓reduceDIte]
  let e : (G ⧸ r.subgroup) × r.subgroup ≃ G :=
    { toFun := fun ⟨c, u⟩ ↦ c.out * u.1
      invFun := fun g ↦ ⟨QuotientGroup.mk g, ⟨(QuotientGroup.mk g : G ⧸ r.subgroup).out⁻¹ * g,
        QuotientGroup.eq.mp (QuotientGroup.mk g : G ⧸ r.subgroup).out_eq'⟩⟩
      left_inv := fun ⟨c, u⟩ ↦ by
        have h1 : (QuotientGroup.mk (c.out * u.1) : G ⧸ r.subgroup) = c :=
          (QuotientGroup.eq.mpr (by simp [u.2])).trans c.out_eq'
        exact Prod.ext h1 (Subtype.ext (by
          change (QuotientGroup.mk (c.out * u.1) : G ⧸ r.subgroup).out⁻¹ * (c.out * u.1) = u.1
          rw [h1]; simp))
      right_inv := fun _ ↦ by simp }
  rw [← Fintype.sum_equiv e (fun p' ↦ f (e p')) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; change _ = ∑ u : r.subgroup, f (c.out * u.1)
  have hsum_u : (∑ u : r.subgroup, f (c.out * u.1)) = (Nat.card r.subgroup : K) * f c.out := by
    simp_rw [hf_right c.out, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      nsmul_eq_mul]
  rw [hsum_u]; congr 1; induction c using QuotientGroup.induction_on with | H g =>
  have hrel' : g⁻¹ * (QuotientGroup.mk g : G ⧸ r.subgroup).out ∈ r.subgroup := by
    have hrel := r.subgroup.inv_mem
      (QuotientGroup.eq.mp (QuotientGroup.mk g : G ⧸ r.subgroup).out_eq')
    convert hrel using 1; group
  have hgu : (QuotientGroup.mk g : G ⧸ r.subgroup).out =
      g * (g⁻¹ * (QuotientGroup.mk g : G ⧸ r.subgroup).out) := by group
  rw [cosetSpeciesTerm_mk, hgu]
  exact (hf_right g ⟨g⁻¹ * (QuotientGroup.mk g : G ⧸ r.subgroup).out, hrel'⟩).symm

/-- **Remark 3.3 (unfiltered explicit formula for primitive idempotents)**:
$$e^{G,A}_{H,\Phi} = \frac{1}{\lvert N_G(H,\Phi) \rvert \lvert \mathrm{Hom}(H, A) \rvert}
\sum_{K \le H} \sum_{\phi \in \mathrm{Hom}(H, A)} \lvert K \rvert \mu(K, H) \Phi(\phi^{-1})
[K, \phi|_K]_G.$$ -/
theorem primitiveIdempotent_eq_sum (p : DualSubcharacter G A K) :
    primitiveIdempotent K G A p =
      let _ := Classical.decEq (Subgroup G); let _ := Fintype.ofFinite (Subgroup G)
      let _ : DecidableRel (α := Subgroup G) (· ≤ ·) := fun _ _ ↦ Classical.propDecidable _
      let _ : DecidableLT (Subgroup G) := fun _ _ ↦ Classical.propDecidable _
      let _ : Finite (p.subgroup →* A) := finite_monoidHom_subgroup p.subgroup
      let _ := Fintype.ofFinite (p.subgroup →* A)
      let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
      ((Nat.card p.stabilizer : K) * (Nat.card (p.subgroup →* A) : K))⁻¹ •
        ∑ L ∈ (Finset.Iic p.subgroup).attach, ∑ φ : p.subgroup →* A,
          ((Nat.card L.1 : K) * IncidenceAlgebra.mu K L.1 p.subgroup *
            ((p.hom φ⁻¹ : Kˣ) : K)) • FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk
              ⟨L.1, φ.comp (Subgroup.inclusion (Finset.mem_Iic.mp L.2))⟩) := by
  classical
  let _ := Fintype.ofFinite (Subgroup G); let _ := Fintype.ofFinite G
  let _ : Finite (p.subgroup →* A) := finite_monoidHom_subgroup p.subgroup
  let _ := Fintype.ofFinite (p.subgroup →* A)
  let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  apply (boltjeYilmaz_speciesAlgEquiv K G A).injective; ext o
  induction o using DualSubcharacterOrbit.ind with | h q =>
  rw [boltjeYilmaz_speciesAlgEquiv_apply_mk, speciesAlgHom_primitiveIdempotent]
  dsimp only; rw [map_smul, Pi.smul_apply, smul_eq_mul, map_sum]
  simp_rw [Finset.sum_apply, map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    boltjeYilmaz_speciesAlgEquiv_apply_mk]
  let ι (L : {L : Subgroup G // L ∈ Finset.Iic p.subgroup}) :=
    Subgroup.inclusion (Finset.mem_Iic.mp L.2)
  have hterm :
      (∑ L ∈ (Finset.Iic p.subgroup).attach, ∑ φ : p.subgroup →* A,
        ((Nat.card L.1 : K) * IncidenceAlgebra.mu K L.1 p.subgroup * ((p.hom φ⁻¹ : Kˣ) : K)) *
          speciesAlgHom K G A q (FiberedBurnsideAlgebra.basis
            (SubcharacterOrbit.mk ⟨L.1, φ.comp (ι L)⟩))) =
      ∑ g : G, ∑ L ∈ (Finset.Iic p.subgroup).attach, IncidenceAlgebra.mu K L.1 p.subgroup *
        if hqL : q.subgroup ≤ MulAut.conj g • L.1 then
          ∑ φ : p.subgroup →* A, (((p.hom φ⁻¹ * q.hom
            ((Subcharacter.conjHom g (φ.comp (ι L))).comp (Subgroup.inclusion hqL))) : Kˣ) : K)
        else 0 := by
    have h1 : ∀ L ∈ (Finset.Iic p.subgroup).attach,
        (∑ φ : p.subgroup →* A,
          ((Nat.card L.1 : K) * IncidenceAlgebra.mu K L.1 p.subgroup * ((p.hom φ⁻¹ : Kˣ) : K)) *
            speciesAlgHom K G A q (FiberedBurnsideAlgebra.basis
              (SubcharacterOrbit.mk ⟨L.1, φ.comp (ι L)⟩))) =
        ∑ φ : p.subgroup →* A, ∑ g : G, IncidenceAlgebra.mu K L.1 p.subgroup *
          if hqL : q.subgroup ≤ MulAut.conj g • L.1 then
            (((p.hom φ⁻¹ * q.hom
              ((Subcharacter.conjHom g (φ.comp (ι L))).comp (Subgroup.inclusion hqL))) : Kˣ) : K)
          else 0 := fun L _ ↦ Finset.sum_congr rfl fun φ _ ↦ by
      have hassoc : ((Nat.card L.1 : K) * IncidenceAlgebra.mu K L.1 p.subgroup *
            ((p.hom φ⁻¹ : Kˣ) : K)) * speciesAlgHom K G A q (FiberedBurnsideAlgebra.basis
              (SubcharacterOrbit.mk ⟨L.1, φ.comp (ι L)⟩)) =
          IncidenceAlgebra.mu K L.1 p.subgroup * ((p.hom φ⁻¹ : Kˣ) : K) *
            ((Nat.card L.1 : K) * speciesAlgHom K G A q (FiberedBurnsideAlgebra.basis
              (SubcharacterOrbit.mk ⟨L.1, φ.comp (ι L)⟩))) := by ring
      have hcard := card_subgroup_mul_speciesAlgHom_basis q ⟨L.1, φ.comp (ι L)⟩
      dsimp only at hcard; rw [hassoc, hcard, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_; split_ifs with hqL
      · rw [Units.val_mul]; ring
      · ring
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl fun L _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun L _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1; split_ifs <;> simp
  have hg_eval : ∀ g : G,
      (∑ L ∈ (Finset.Iic p.subgroup).attach, IncidenceAlgebra.mu K L.1 p.subgroup *
        if hqL : q.subgroup ≤ MulAut.conj g • L.1 then
          ∑ φ : p.subgroup →* A, (((p.hom φ⁻¹ * q.hom
            ((Subcharacter.conjHom g (φ.comp (ι L))).comp (Subgroup.inclusion hqL))) : Kˣ) : K)
        else 0) = if g • p = q then (Nat.card (p.subgroup →* A) : K) else 0 := fun g ↦ by
    let U : Subgroup G := MulAut.conj g⁻¹ • q.subgroup
    have hiff_U : ∀ L : Subgroup G, q.subgroup ≤ MulAut.conj g • L ↔ U ≤ L := fun L ↦
      ⟨fun h ↦ by simpa [U, ← mul_smul, ← map_mul] using
        (Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g⁻¹)).mpr h,
       fun h ↦ by simpa [U, ← mul_smul, ← map_mul] using
        (Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g)).mpr h⟩
    have hU_ne : U ≠ p.subgroup → g • p ≠ q := fun hne hgp ↦ hne <| by
      have hsub_gp : MulAut.conj g • p.subgroup = q.subgroup :=
        congrArg DualSubcharacter.subgroup hgp
      dsimp only [U]; rw [← hsub_gp, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
    by_cases hUp : U ≤ p.subgroup
    · let ψg : (p.subgroup →* A) →* Kˣ :=
        { toFun := fun φ ↦ p.hom φ⁻¹ * q.hom ((Subcharacter.conjHom g
            (φ.comp (Subgroup.inclusion hUp))).comp (Subgroup.inclusion ((hiff_U U).mpr le_rfl)))
          map_one' := by
            have h1 : ((Subcharacter.conjHom g ((1 : p.subgroup →* A).comp
                (Subgroup.inclusion hUp))).comp
                (Subgroup.inclusion ((hiff_U U).mpr le_rfl))) = 1 := by ext; rfl
            rw [inv_one, map_one, h1, map_one, mul_one]
          map_mul' := fun φ₁ φ₂ ↦ by
            rw [mul_inv, map_mul]
            have hm : ((Subcharacter.conjHom g ((φ₁ * φ₂).comp (Subgroup.inclusion hUp))).comp
                (Subgroup.inclusion ((hiff_U U).mpr le_rfl))) =
              ((Subcharacter.conjHom g (φ₁.comp (Subgroup.inclusion hUp))).comp
                (Subgroup.inclusion ((hiff_U U).mpr le_rfl))) *
              ((Subcharacter.conjHom g (φ₂.comp (Subgroup.inclusion hUp))).comp
                (Subgroup.inclusion ((hiff_U U).mpr le_rfl))) := by ext ⟨x, hx⟩; simp
            rw [hm, map_mul]; exact mul_mul_mul_comm _ _ _ _ }
      have hL_eq : ∀ L ∈ (Finset.Iic p.subgroup).attach,
          (IncidenceAlgebra.mu K L.1 p.subgroup *
            if hqL : q.subgroup ≤ MulAut.conj g • L.1 then
              ∑ φ : p.subgroup →* A, (((p.hom φ⁻¹ * q.hom ((Subcharacter.conjHom g
                (φ.comp (ι L))).comp (Subgroup.inclusion hqL))) : Kˣ) : K)
            else 0) = if L.1 ∈ Finset.Icc U p.subgroup then
            IncidenceAlgebra.mu K L.1 p.subgroup * (∑ φ : p.subgroup →* A, ((ψg φ : Kˣ) : K))
          else 0 := fun L _ ↦ by
        by_cases hUL : U ≤ L.1
        · have h1 : q.subgroup ≤ MulAut.conj g • L.1 := (hiff_U L.1).mpr hUL
          have h2 : L.1 ∈ Finset.Icc U p.subgroup := Finset.mem_Icc.mpr ⟨hUL, Finset.mem_Iic.mp L.2⟩
          simp only [h1, h2, ↓reduceDIte, ↓reduceIte]; rfl
        · have h1 : ¬ q.subgroup ≤ MulAut.conj g • L.1 := mt (hiff_U L.1).mp hUL
          have h2 : L.1 ∉ Finset.Icc U p.subgroup := fun hm ↦ hUL (Finset.mem_Icc.mp hm).1
          simp only [h1, h2, ↓reduceDIte, ↓reduceIte, mul_zero]
      have hsum_Icc :
          (∑ L ∈ (Finset.Iic p.subgroup).attach,
            if L.1 ∈ Finset.Icc U p.subgroup then
              IncidenceAlgebra.mu K L.1 p.subgroup * (∑ φ : p.subgroup →* A, ((ψg φ : Kˣ) : K))
            else 0) = (∑ L ∈ Finset.Icc U p.subgroup, IncidenceAlgebra.mu K L p.subgroup) *
            (∑ φ : p.subgroup →* A, ((ψg φ : Kˣ) : K)) := by
        rw [← Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_bij (fun L _ ↦ L.1) (fun L hL ↦ (Finset.mem_filter.mp hL).2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun L hL ↦ ⟨⟨L, Finset.mem_Iic.mpr (Finset.mem_Icc.mp hL).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hL⟩, rfl⟩) (fun _ _ ↦ rfl)
      have hmob : (∑ L ∈ Finset.Icc U p.subgroup, IncidenceAlgebra.mu K L p.subgroup) =
          if U = p.subgroup then 1 else 0 := by
        have hzm : ((IncidenceAlgebra.zeta K * IncidenceAlgebra.mu K :
            IncidenceAlgebra K (Subgroup G)) U p.subgroup) =
            (1 : IncidenceAlgebra K (Subgroup G)) U p.subgroup := by
          rw [IncidenceAlgebra.zeta_mul_mu]
        rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply] at hzm
        refine Eq.trans ?_ hzm; refine Finset.sum_congr rfl fun L hL ↦ ?_
        simp only [IncidenceAlgebra.zeta_apply, (Finset.mem_Icc.mp hL).1, ↓reduceIte, one_mul]
      rw [Finset.sum_congr rfl hL_eq, hsum_Icc, hmob]
      by_cases hEq : U = p.subgroup
      · simp only [hEq, ↓reduceIte, one_mul]
        have hsub_gp : (g • p).subgroup = q.subgroup := by
          change MulAut.conj g • p.subgroup = q.subgroup
          rw [← hEq, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
        by_cases hψ1 : ψg = 1
        · have hgp : g • p = q := by
            refine DualSubcharacter.ext hsub_gp fun η η' hη ↦ ?_
            have hηeq : η' = η.comp (Subgroup.inclusion hsub_gp.ge) :=
              MonoidHom.ext fun ⟨x, hx⟩ ↦ (hη x (hsub_gp.symm ▸ hx) hx).symm
            subst hηeq; set φ : p.subgroup →* A := (conjHomMulEquiv g p.subgroup).symm η
            have h1 : p.hom φ = q.hom ((Subcharacter.conjHom g
                (φ.comp (Subgroup.inclusion hUp))).comp
                (Subgroup.inclusion ((hiff_U U).mpr le_rfl))) := by
              have h0 := (DFunLike.congr_fun hψ1 φ).trans (MonoidHom.one_apply φ)
              change p.hom φ⁻¹ * _ = 1 at h0; rw [map_inv] at h0; exact inv_mul_eq_one.mp h0
            have h2 : ((Subcharacter.conjHom g (φ.comp (Subgroup.inclusion hUp))).comp
                (Subgroup.inclusion ((hiff_U U).mpr le_rfl))) =
                η.comp (Subgroup.inclusion hsub_gp.ge) := by
              ext ⟨x, hx⟩; simp only [MonoidHom.comp_apply, Subcharacter.conjHom_apply,
                φ, conjHomMulEquiv_symm_apply]
              exact congrArg η (Subtype.ext (by simp only [Subgroup.coe_inclusion]; group))
            rw [h2] at h1; exact h1
          simp only [hgp, ↓reduceIte, hψ1, MonoidHom.one_apply, Units.val_one,
            Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one]
        · have hgp : g • p ≠ q := fun hgp ↦ hψ1 <| MonoidHom.ext fun φ ↦ by
            subst hgp; change p.hom φ⁻¹ * (g • p).hom (Subcharacter.conjHom g φ) = 1
            rw [DualSubcharacter.smul_hom_conjHom, map_inv]; exact inv_mul_cancel _
          simp only [hgp, ↓reduceIte]
          exact sum_hom_units_eq_zero ((Units.coeHom K).comp ψg) fun h1 ↦
            hψ1 (MonoidHom.ext fun φ ↦ Units.ext (DFunLike.congr_fun h1 φ))
      · have hne_gp : g • p ≠ q := hU_ne hEq; simp only [hEq, hne_gp, ↓reduceIte, zero_mul]
    · have hne_gp : g • p ≠ q := hU_ne fun h ↦ hUp h.le; simp only [hne_gp, ↓reduceIte]
      exact Finset.sum_eq_zero fun L _ ↦ mul_eq_zero.mpr <| Or.inr <| dite_eq_right
        fun h ↦ False.elim (hUp (((hiff_U L.1).mp h).trans (Finset.mem_Iic.mp L.2)))
  rw [hterm, Finset.sum_congr rfl fun g _ ↦ hg_eval g]
  have hstab_ne : (Nat.card p.stabilizer : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hhom_ne : (Nat.card (p.subgroup →* A) : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  by_cases ho : DualSubcharacterOrbit.mk q = DualSubcharacterOrbit.mk p
  · simp only [ho, ↓reduceIte]; obtain ⟨g₀, hg₀⟩ := DualSubcharacterOrbit.mk_eq_mk_iff.mp ho.symm
    let e : p.stabilizer ≃ {g : G // g • p = q} :=
      { toFun := fun u ↦
          ⟨g₀ * u.1, by rw [mul_smul, DualSubcharacter.mem_stabilizer_iff.mp u.2, hg₀]⟩
        invFun := fun g ↦ ⟨g₀⁻¹ * g.1, by
          rw [DualSubcharacter.mem_stabilizer_iff, mul_smul, g.2, ← hg₀, inv_smul_smul]⟩
        left_inv := fun u ↦ Subtype.ext (inv_mul_cancel_left g₀ u.1)
        right_inv := fun g ↦ Subtype.ext (mul_inv_cancel_left g₀ g.1) }
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card, ← Nat.card_congr e,
      inv_mul_cancel₀ (mul_ne_zero hstab_ne hhom_ne)]
  · simp only [ho, ↓reduceIte]; rw [Finset.sum_eq_zero fun g _ ↦ ?_, mul_zero]
    have hne_g : g • p ≠ q := fun hg ↦ ho (DualSubcharacterOrbit.mk_eq_mk_iff.mpr ⟨g, hg⟩).symm
    simp only [hne_g, ↓reduceIte]

/-- **Boltje–Yılmaz Theorem 3.2 (`\thlabel{BolYilIds}`)**: for each $(H, \Phi) \in \mathcal{D}_G^A$,
$$e^{G,A}_{H,\Phi} = \frac{1}{\lvert N_G(H,\Phi) \rvert \lvert \mathrm{Hom}(H, A) \rvert}
\sum_{\substack{K \le H,\\ \Phi|_{K^\perp} = 1}} \sum_{\phi \in \mathrm{Hom}(H, A)}
\lvert K \rvert \mu(K, H) \Phi(\phi^{-1}) [K, \phi|_K]_G,$$
where $K^\perp = \ker(\mathrm{res}^H_K)$. -/
theorem primitiveIdempotent_eq_sum_perp (p : DualSubcharacter G A K) :
    primitiveIdempotent K G A p =
      let _ := Classical.decEq (Subgroup G); let _ := Fintype.ofFinite (Subgroup G)
      let _ : DecidableRel (α := Subgroup G) (· ≤ ·) := fun _ _ ↦ Classical.propDecidable _
      let _ : DecidableLT (Subgroup G) := fun _ _ ↦ Classical.propDecidable _
      let _ : Finite (p.subgroup →* A) := finite_monoidHom_subgroup p.subgroup
      let _ := Fintype.ofFinite (p.subgroup →* A)
      let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
      let _ := Classical.decPred fun L : {L : Subgroup G // L ∈ Finset.Iic p.subgroup} ↦
        ∀ φ : p.subgroup →* A,
          φ.comp (Subgroup.inclusion (Finset.mem_Iic.mp L.2)) = 1 → p.hom φ = 1
      ((Nat.card p.stabilizer : K) * (Nat.card (p.subgroup →* A) : K))⁻¹ •
        ∑ L ∈ (Finset.Iic p.subgroup).attach.filter (fun L ↦
          ∀ φ : p.subgroup →* A,
            φ.comp (Subgroup.inclusion (Finset.mem_Iic.mp L.2)) = 1 → p.hom φ = 1),
          ∑ φ : p.subgroup →* A,
            ((Nat.card L.1 : K) * IncidenceAlgebra.mu K L.1 p.subgroup *
              ((p.hom φ⁻¹ : Kˣ) : K)) • FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk
                ⟨L.1, φ.comp (Subgroup.inclusion (Finset.mem_Iic.mp L.2))⟩) := by
  classical
  let _ := Fintype.ofFinite (Subgroup G); let _ := Fintype.ofFinite G
  let _ := finite_monoidHom_subgroup (A := A) p.subgroup
  let _ := Fintype.ofFinite (p.subgroup →* A)
  let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  rw [primitiveIdempotent_eq_sum]; dsimp only; rw [Finset.sum_filter]
  congr 1; refine Finset.sum_congr rfl fun L _ ↦ ?_; split_ifs with hperp; · rfl
  push Not at hperp; obtain ⟨χ₀, hχ₀_res, hχ₀_ne⟩ := hperp
  set S : FiberedBurnsideAlgebra K G A := ∑ φ : p.subgroup →* A,
    ((Nat.card L.1 : K) * IncidenceAlgebra.mu K L.1 p.subgroup * ((p.hom φ⁻¹ : Kˣ) : K)) •
      FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk
        ⟨L.1, φ.comp (Subgroup.inclusion (Finset.mem_Iic.mp L.2))⟩)
  have hshift : (((p.hom χ₀)⁻¹ : Kˣ) : K) • S = S := by
    dsimp only [S]; rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft χ₀) _ _ fun φ ↦ ?_; rw [Equiv.coe_mulLeft, smul_smul]
    have hres_eq : (χ₀ * φ).comp (Subgroup.inclusion (Finset.mem_Iic.mp L.2)) =
        φ.comp (Subgroup.inclusion (Finset.mem_Iic.mp L.2)) := by
      ext ⟨x, hx⟩; simp only [MonoidHom.comp_apply, MonoidHom.mul_apply]
      rw [show χ₀ ((Subgroup.inclusion (Finset.mem_Iic.mp L.2)) ⟨x, hx⟩) = 1 from
        DFunLike.congr_fun hχ₀_res ⟨x, hx⟩, one_mul]
    rw [show (((p.hom χ₀)⁻¹ : Kˣ) : K) * ((Nat.card L.1 : K) * IncidenceAlgebra.mu K L.1
          p.subgroup * ((p.hom φ⁻¹ : Kˣ) : K)) = (Nat.card L.1 : K) * IncidenceAlgebra.mu K L.1
          p.subgroup * ((p.hom (χ₀ * φ)⁻¹ : Kˣ) : K) by
        rw [mul_inv, map_mul, map_inv p.hom χ₀, Units.val_mul]; ring, hres_eq]
  change S = 0
  exact (smul_eq_zero.mp (by rw [sub_smul, one_smul, hshift, sub_self] :
    (1 - (((p.hom χ₀)⁻¹ : Kˣ) : K)) • S = 0)).resolve_left fun h0 ↦
    hχ₀_ne (inv_eq_one.mp (Units.ext (sub_eq_zero.mp h0).symm))

end PrimitiveIdempotents
end Papers.arxiv_2406_14513
