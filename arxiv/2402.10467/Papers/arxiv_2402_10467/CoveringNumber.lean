module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Namrata Arvind, Saikat Panja, "Character
   covering number of $\mathrm{PSL}_2 (q)$", arXiv:2402.10467v1, https://arxiv.org/abs/2402.10467v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.CharacterTable.Constituents
public import TauCeti.RepresentationTheory.CharacterTable.Kernel
public import TauCeti.RepresentationTheory.Tensor.Power
import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.GroupTheory.Perm.FinThree.Character
import TauCeti.RepresentationTheory.CharacterTable.FixedPointCount
import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import TauCeti.RepresentationTheory.Symmetric.SignCharacter
import TauCeti.RepresentationTheory.Symmetric.Standard

/-!
# Character Covering Exponent and Character Covering Number of Finite Groups

This module formalizes the general representation-theoretic definitions and structural properties
underlying character covering numbers of finite groups over `ℂ`: faithful complex characters and
their simple-group characterization, power covering of the irreducible characters `Irr(G)` by
powers `χ ^ n`, monotonicity of irreducible constituents under character multiplication and
exponentiation, the covering exponent `e(χ)`, the character covering number of a finite group,
and a complete concrete evaluation on the symmetric group `Equiv.Perm (Fin 3)` (`S₃`).

All declarations in this module are proved unconditionally under standard Lean axioms.

## Main declarations

* `IsFaithfulCharacter`, `isFaithfulCharacter_def`, `isFaithfulCharacter_iff`,
  `isFaithfulCharacter_character_iff`, `isFaithfulCharacter_star_iff`,
  `isFaithfulCharacter_iff_ne_one_of_isSimpleGroup`: complex character faithfulness and simple-group
  equivalence with `χ ≠ 1`.
* `IsPowerCovering`, `isPowerCovering_def`, `isPowerCovering_iff`, `character_tensorPower_eq_pow`,
  `isPowerCovering_star_iff`, `subset_irreducibleConstituents_mul`, `IsPowerCovering.succ_of_fdRep`,
  `IsPowerCovering.mono_of_fdRep`, `IsPowerCovering.mono_of_mem_irreducibleCharacters`,
  `not_isPowerCovering_zero_of_nontrivial`: power covering of `Irr(G)` and constituent monotonicity.
* `coveringExponent`, `characterCoveringNumber`, `characterCoveringNumber_eq_of_forall_of_exists`,
  `characterCoveringNumber_eq_of_isSimpleGroup`: covering exponent `e(χ)`, character covering
  number, and exact evaluation criteria.
* `exists_nontrivial_nonfaithful_irreducibleCharacter_perm_fin_three`,
  `characterCoveringNumber_perm_fin_three`: concrete benchmark on `Equiv.Perm (Fin 3)` (`S₃`).

## Source correspondence

* `arXiv:2402.10467`, `main.tex` (lines 104–108) and `intro.tex` (lines 2–29):
  - `c(χ)` and `c(χ ^ n) = Irr(G)`: `IsPowerCovering`, `subset_irreducibleConstituents_mul`,
    `IsPowerCovering.mono_of_mem_irreducibleCharacters`.
  - `e(χ)` and `max_{χ ∈ Irr(G), χ faithful} e(χ)`: `IsFaithfulCharacter`, `coveringExponent`,
    `characterCoveringNumber`, `characterCoveringNumber_eq_of_forall_of_exists`.
  - Simple-group reduction and non-faithful comparison (`intro.tex`, lines 15–21):
    `isFaithfulCharacter_iff_ne_one_of_isSimpleGroup`,
    `characterCoveringNumber_eq_of_isSimpleGroup`,
    `exists_nontrivial_nonfaithful_irreducibleCharacter_perm_fin_three`,
    `characterCoveringNumber_perm_fin_three`.
-/

public section

namespace Papers.arxiv_2402_10467

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

/-! ### Section 1: Faithful Complex Characters and Simple-Group Characterization -/

section FaithfulCharacters

/-- A complex-valued function `χ : G → ℂ` on a group `G` is a **faithful character** (in the
character-kernel sense) if `χ g = χ 1` implies `g = 1` for every `g : G`. For the character of a
finite-dimensional complex representation of a finite group, this holds if and only if the
underlying representation is injective. -/
def IsFaithfulCharacter {G : Type u} [Group G] (χ : G → ℂ) : Prop :=
  ∀ g : G, χ g = χ 1 → g = 1

/-- Defining formula for `IsFaithfulCharacter`. -/
theorem isFaithfulCharacter_def {G : Type u} [Group G] (χ : G → ℂ) :
    IsFaithfulCharacter χ = ∀ g : G, χ g = χ 1 → g = 1 := (rfl)

/-- Pointwise characterization of `IsFaithfulCharacter`. -/
@[grind =]
theorem isFaithfulCharacter_iff {G : Type u} [Group G] {χ : G → ℂ} :
    IsFaithfulCharacter χ ↔ ∀ g : G, χ g = χ 1 → g = 1 := Iff.rfl

/-- On a finite group, the character of `V : FDRep ℂ G` satisfies `IsFaithfulCharacter` if and
only if the underlying group representation `V.ρ` is injective. -/
@[simp]
theorem isFaithfulCharacter_character_iff {G : Type u} [Group G] [Finite G] (V : FDRep ℂ G) :
    IsFaithfulCharacter V.character ↔ Function.Injective V.ρ := by
  rw [isFaithfulCharacter_iff, ← V.ker_eq_bot_iff (fun g ↦ isOfFinOrder_of_finite g),
    MonoidHom.ker_eq_bot_iff]

/-- Complex conjugation preserves `IsFaithfulCharacter`. -/
@[simp]
theorem isFaithfulCharacter_star_iff {G : Type u} [Group G] {χ : G → ℂ} :
    IsFaithfulCharacter (star χ) ↔ IsFaithfulCharacter χ := by
  simp only [isFaithfulCharacter_iff, Pi.star_apply, star_inj]

/-- The constant-`1` trivial character on a nontrivial group is not faithful. -/
theorem not_isFaithfulCharacter_one {G : Type u} [Group G] [Nontrivial G] :
    ¬ IsFaithfulCharacter (1 : G → ℂ) := by
  rw [isFaithfulCharacter_iff]; push Not
  obtain ⟨g, hg⟩ := exists_ne (1 : G); exact ⟨g, rfl, hg⟩

/-- If an irreducible representation `ρ` of `G` over a field `k` acts trivially (`ρ.ker = ⊤`),
then its carrier has dimension `1` and its character is the constant function `1`. -/
private theorem character_eq_one_of_ker_eq_top_of_isIrreducible {k : Type*} {G : Type u}
    {W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G W) (hρ : ρ.IsIrreducible) (hker : ρ.ker = ⊤) :
    ρ.character = 1 := by
  have : Nontrivial W := hρ.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  have hact : ∀ g : G, ρ g = 1 := fun g ↦ MonoidHom.mem_ker.mp (hker ▸ Subgroup.mem_top g)
  let line : Subrepresentation ρ :=
    { toSubmodule := k ∙ v
      apply_mem_toSubmodule g _ hw := by rw [hact g, one_apply_eq_self]; exact hw }
  have hne_bot : line ≠ ⊥ := fun hbot ↦ hv <| by
    have hmem : v ∈ line.toSubmodule := Submodule.mem_span_singleton_self v
    rw [hbot] at hmem; exact Submodule.mem_bot k |>.mp hmem
  have hline_top : line = ⊤ := by
    have : ρ.IsIrreducible := hρ
    exact (IsSimpleOrder.eq_bot_or_eq_top line).resolve_left hne_bot
  have hfin : Module.finrank k W = 1 :=
    (finrank_eq_one_iff_of_ne_zero v hv).mpr (congrArg Subrepresentation.toSubmodule hline_top)
  funext g
  rw [Pi.one_apply, Representation.character, hact g, LinearMap.trace_one, hfin, Nat.cast_one]

/-- On a finite simple group `G`, an irreducible complex character `χ` is faithful if and only if
it is not the trivial character `1`. -/
theorem isFaithfulCharacter_iff_ne_one_of_isSimpleGroup (G : Type u) [Group G] [Finite G]
    [IsSimpleGroup G] {χ : G → ℂ} (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ G) :
    IsFaithfulCharacter χ ↔ χ ≠ 1 := by
  obtain ⟨n, ρ, hρ, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hχ
  let V : FDRep ℂ G := FDRep.of ρ
  have hchar : V.character = ρ.character := rfl
  refine ⟨fun hfaith h1 ↦ not_isFaithfulCharacter_one (h1 ▸ hfaith), fun hne ↦ ?_⟩
  rcases Subgroup.Normal.eq_bot_or_eq_top V.ρ.ker with hbot | htop
  · rwa [← hchar, isFaithfulCharacter_character_iff, ← MonoidHom.ker_eq_bot_iff]
  · exfalso
    have hker_ρ : ρ.ker = ⊤ := by simpa [V, FDRep.of_ρ'] using htop
    exact hne (character_eq_one_of_ker_eq_top_of_isIrreducible ρ hρ hker_ρ)

end FaithfulCharacters

/-! ### Section 2: Power Covering, Constituent Multiplication, and Upward Monotonicity -/

section PowerCovering

/-- For a function `χ : G → ℂ` on a finite group `G` and a natural number `n : ℕ`,
`IsPowerCovering χ n` states that the irreducible constituents of the `n`-th pointwise power
`χ ^ n` exhaust all irreducible complex characters of `G`, i.e., `c(χ ^ n) = Irr(G)`. -/
def IsPowerCovering {G : Type u} [Group G] [Fintype G] (χ : G → ℂ) (n : ℕ) : Prop :=
  TauCeti.irreducibleConstituents ℂ (χ ^ n) = TauCeti.irreducibleCharacters ℂ G

/-- Defining formula for `IsPowerCovering`. -/
theorem isPowerCovering_def {G : Type u} [Group G] [Fintype G] (χ : G → ℂ) (n : ℕ) :
    IsPowerCovering χ n =
      (TauCeti.irreducibleConstituents ℂ (χ ^ n) = TauCeti.irreducibleCharacters ℂ G) :=
  (rfl)

/-- Explicit character-pairing characterization of `IsPowerCovering`: `χ ^ n` covers `Irr(G)` if
and only if its normalized pairing against every irreducible complex character of `G` is nonzero. -/
@[grind =]
theorem isPowerCovering_iff {G : Type u} [Group G] [Fintype G] {χ : G → ℂ} {n : ℕ} :
    IsPowerCovering χ n ↔
      ∀ ψ ∈ TauCeti.irreducibleCharacters ℂ G,
        (Nat.card G : ℂ)⁻¹ * ∑ g : G, χ g ^ n * ψ g⁻¹ ≠ 0 := by
  rw [IsPowerCovering, Set.Subset.antisymm_iff]
  simp only [TauCeti.irreducibleConstituents_subset_irreducibleCharacters, true_and]
  exact ⟨fun h ψ hψ ↦ (TauCeti.mem_irreducibleConstituents_iff.mp (h hψ)).2,
    fun h ψ hψ ↦ TauCeti.mem_irreducibleConstituents_iff.mpr ⟨hψ, by simpa using h ψ hψ⟩⟩

/-- The character of the `n`-fold tensor power `V.tensorPower n` equals the `n`-th pointwise power
`V.character ^ n`. -/
theorem character_tensorPower_eq_pow {k : Type*} {G : Type u} [Field k] [Monoid G]
    (V : FDRep k G) (n : ℕ) :
    (V.tensorPower n).character = V.character ^ n :=
  funext fun g ↦ by rw [FDRep.char_tensorPower, Pi.pow_apply]

/-- Complex conjugation maps an irreducible complex character to an irreducible complex character
(afforded by the dual representation). -/
private theorem star_mem_irreducibleCharacters {G : Type u} [Group G] [Finite G] {ψ : G → ℂ}
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ G) :
    star ψ ∈ TauCeti.irreducibleCharacters ℂ G := by
  obtain ⟨n, ρ, hρ, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hψ
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have : ρ.IsIrreducible := hρ
  have hchar_dual : ρ.dual.character = star ρ.character := funext fun g ↦ by
    rw [Representation.char_dual, Pi.star_apply, RCLike.star_def, Representation.conj_char]
  have hnorm : TauCeti.ClassFunction.characterPairing
      (TauCeti.ClassFunction.ofCharacter ρ.dual)
      (TauCeti.ClassFunction.ofCharacter ρ.dual) = 1 := by
    rw [TauCeti.ClassFunction.characterPairing_ofCharacter]
    simp only [Representation.char_dual]
    have hsum : (∑ g : G, ρ.character g⁻¹ * ρ.character g⁻¹⁻¹) =
        ∑ g : G, ρ.character g * ρ.character g⁻¹ :=
      Fintype.sum_equiv (Equiv.inv G) _ _ fun _ ↦ rfl
    rw [hsum, ← TauCeti.ClassFunction.characterPairing_ofCharacter,
      TauCeti.ClassFunction.characterPairing_ofCharacter_self]
  let V : FDRep ℂ G := FDRep.of ρ.dual
  have hcoe : (TauCeti.ClassFunction.ofCharacter ρ.dual : G → ℂ) = V.character :=
    funext fun g ↦ TauCeti.ClassFunction.ofCharacter_apply ρ.dual g
  have hmem := TauCeti.mem_irreducibleCharacters_of_characterPairing_self_eq_one
    (hcoe ▸ TauCeti.character_mem_virtualCharacters V) hnorm
    (n := Module.finrank ℂ (Module.Dual ℂ (Fin n → ℂ)))
    (by rw [TauCeti.ClassFunction.ofCharacter_apply, Representation.char_one])
  rwa [hcoe, FDRep.character_of, hchar_dual] at hmem

/-- Complex conjugation preserves `IsPowerCovering` for any complex function `χ : G → ℂ`. -/
@[simp]
theorem isPowerCovering_star_iff {G : Type u} [Group G] [Fintype G] {χ : G → ℂ} {n : ℕ} :
    IsPowerCovering (star χ) n ↔ IsPowerCovering χ n := by
  have key : ∀ φ : G → ℂ, IsPowerCovering φ n → IsPowerCovering (star φ) n := by
    intro φ hφ
    rw [isPowerCovering_iff] at hφ ⊢
    intro ψ hψ
    have hpair := hφ (star ψ) (star_mem_irreducibleCharacters hψ)
    have hconj : star ((Nat.card G : ℂ)⁻¹ * ∑ g : G, φ g ^ n * (star ψ) g⁻¹) =
        (Nat.card G : ℂ)⁻¹ * ∑ g : G, (star φ) g ^ n * ψ g⁻¹ := by
      have hcard_star : star (Nat.card G : ℂ) = (Nat.card G : ℂ) := by
        rw [RCLike.star_def, map_natCast]
      rw [star_mul', star_inv₀, hcard_star, star_sum]
      congr 1
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [star_mul', star_pow, Pi.star_apply, Pi.star_apply, star_star]
    exact fun hzero ↦ hpair (star_eq_zero.mp (hconj.trans hzero))
  exact ⟨fun h ↦ star_star χ ▸ key (star χ) h, key χ⟩

/-- Multiplicity positivity helper: if the `i`-th enumerated irreducible character is a constituent
of `V.character`, then `0 < dim Hom_G(V.ρ, irreducibleRepresentation ℂ i)`. -/
private theorem finrank_intertwiningMap_pos_of_mem_irreducibleConstituents {G : Type u}
    [Group G] [Fintype G] [Invertible (Nat.card G : ℂ)] (V : FDRep ℂ G)
    {i : Fin (Nat.card (ConjClasses G))}
    (hi : TauCeti.irreducibleCharacter ℂ i ∈ TauCeti.irreducibleConstituents ℂ V.character) :
    0 < Module.finrank ℂ (Representation.IntertwiningMap V.ρ
      (TauCeti.irreducibleRepresentation ℂ i)) := by
  obtain ⟨_, hne⟩ := TauCeti.mem_irreducibleConstituents_iff.mp hi
  refine Nat.pos_of_ne_zero fun h0 ↦ hne ?_
  have hsymm := TauCeti.ClassFunction.characterPairing_symm
    (TauCeti.ClassFunction.ofCharacter V.ρ)
    (TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation ℂ i))
  rw [TauCeti.ClassFunction.characterPairing_ofCharacter,
    TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank] at hsymm
  simp only [FDRep.character_ρ, TauCeti.character_irreducibleRepresentation] at hsymm
  exact hsymm.trans (by simp [h0])

/-- **Constituent-product monotonicity**: if `ψ₁` is an irreducible constituent of `V₁.character`
and `ψ₂` is an irreducible constituent of `V₂.character`, then every irreducible constituent of
`ψ₁ * ψ₂` is an irreducible constituent of `V₁.character * V₂.character`. -/
theorem subset_irreducibleConstituents_mul {G : Type u} [Group G] [Fintype G]
    (V₁ V₂ : FDRep ℂ G) {ψ₁ ψ₂ : G → ℂ}
    (hψ₁ : ψ₁ ∈ TauCeti.irreducibleConstituents ℂ V₁.character)
    (hψ₂ : ψ₂ ∈ TauCeti.irreducibleConstituents ℂ V₂.character) :
    TauCeti.irreducibleConstituents ℂ (ψ₁ * ψ₂) ⊆
      TauCeti.irreducibleConstituents ℂ (V₁.character * V₂.character) := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨i₀, rfl⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ
    (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hψ₁)
  obtain ⟨j₀, rfl⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ
    (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hψ₂)
  let X : Fin (Nat.card (ConjClasses G)) → FDRep ℂ G :=
    fun i ↦ FDRep.of (TauCeti.irreducibleRepresentation ℂ i)
  let m₁ : Fin (Nat.card (ConjClasses G)) → ℕ :=
    fun i ↦ Module.finrank ℂ (Representation.IntertwiningMap V₁.ρ
      (TauCeti.irreducibleRepresentation ℂ i))
  let m₂ : Fin (Nat.card (ConjClasses G)) → ℕ :=
    fun j ↦ Module.finrank ℂ (Representation.IntertwiningMap V₂.ρ
      (TauCeti.irreducibleRepresentation ℂ j))
  have hm₁_pos : 0 < m₁ i₀ := finrank_intertwiningMap_pos_of_mem_irreducibleConstituents V₁ hψ₁
  have hm₂_pos : 0 < m₂ j₀ := finrank_intertwiningMap_pos_of_mem_irreducibleConstituents V₂ hψ₂
  intro θ hθ
  obtain ⟨hθ_irr, hθ_ne⟩ := TauCeti.mem_irreducibleConstituents_iff.mp hθ
  obtain ⟨d, σ, _, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hθ_irr
  let W : FDRep ℂ G := FDRep.of σ
  have hpair_ij : ∀ i j,
      (Nat.card G : ℂ)⁻¹ *
          ∑ g : G, (TauCeti.irreducibleCharacter ℂ i g * TauCeti.irreducibleCharacter ℂ j g) *
            σ.character g⁻¹ =
        (Module.finrank ℂ (W ⟶ X i ⊗ X j) : ℂ) := fun i j ↦ by
    simpa [W, X, FDRep.char_tensor] using
      FDRep.scalar_product_char_eq_finrank_equivariant W (X i ⊗ X j)
  have hn_pos : 0 < Module.finrank ℂ (W ⟶ X i₀ ⊗ X j₀) :=
    Nat.pos_of_ne_zero fun h0 ↦ hθ_ne (by simpa [Pi.mul_apply, h0] using hpair_ij i₀ j₀)
  refine TauCeti.mem_irreducibleConstituents_iff.mpr ⟨hθ_irr, ?_⟩
  have hexp₁ := TauCeti.character_eq_sum_nsmul_irreducibleCharacter V₁
  have hexp₂ := TauCeti.character_eq_sum_nsmul_irreducibleCharacter V₂
  have hdouble :
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, (V₁.character * V₂.character) g * σ.character g⁻¹ =
        ((∑ i, ∑ j, m₁ i * m₂ j * Module.finrank ℂ (W ⟶ X i ⊗ X j) : ℕ) : ℂ) := by
    have hpt : ∀ g : G, (V₁.character * V₂.character) g * σ.character g⁻¹ =
        ∑ i, ∑ j, (m₁ i : ℂ) * (m₂ j : ℂ) *
          ((TauCeti.irreducibleCharacter ℂ i g * TauCeti.irreducibleCharacter ℂ j g) *
            σ.character g⁻¹) := fun g ↦ by
      rw [Pi.mul_apply, hexp₁, hexp₂, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.smul_apply, nsmul_eq_mul, m₁, m₂]; ring
    simp_rw [hpt]
    rw [Finset.sum_comm, Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hpair_ij i j, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ by ring
  rw [hdouble]
  refine Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ?_)
  have hpos_term : 0 < m₁ i₀ * m₂ j₀ * Module.finrank ℂ (W ⟶ X i₀ ⊗ X j₀) :=
    Nat.mul_pos (Nat.mul_pos hm₁_pos hm₂_pos) hn_pos
  have hle_j := Finset.single_le_sum
    (f := fun j ↦ m₁ i₀ * m₂ j * Module.finrank ℂ (W ⟶ X i₀ ⊗ X j))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
  have hle_i := Finset.single_le_sum
    (f := fun i ↦ ∑ j, m₁ i * m₂ j * Module.finrank ℂ (W ⟶ X i ⊗ X j))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
  exact hpos_term.trans_le (hle_j.trans hle_i)

/-- Regular-character column orthogonality identity: `∑_i deg(χ_i) * χ_i(g)` equals `|G|` at `g = 1`
and `0` otherwise. -/
private theorem sum_characterDegree_mul_irreducibleCharacter {G : Type u} [Group G] [Finite G]
    [DecidableEq G] [Invertible (Nat.card G : ℂ)] (g : G) :
    ∑ i : Fin (Nat.card (ConjClasses G)),
        (TauCeti.characterDegree ℂ i : ℂ) * TauCeti.irreducibleCharacter ℂ i g =
      if g = 1 then (Nat.card G : ℂ) else 0 := by
  have hcol := TauCeti.ClassFunction.card_conjClass_mul_sum_char_mul_char_inv
    (TauCeti.irreducibleRepresentation ℂ)
    (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ℂ) (by simp) (1 : G) g⁻¹
  have hcard1 : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
    have hcarrier : (ConjClasses.mk (1 : G)).carrier = {(1 : G)} := by
      ext x
      rw [Set.mem_singleton_iff, ConjClasses.mem_carrier_iff_mk_eq,
        ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
      refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hx ↦ ⟨1, by simp [hx]⟩⟩
      exact mul_left_cancel ((mul_inv_eq_one.mp hc).trans (mul_one c).symm)
    rw [hcarrier]; exact Nat.card_unique
  rw [hcard1, Nat.cast_one, one_mul, inv_inv] at hcol
  have hlhs :
      (∑ i : Fin (Nat.card (ConjClasses G)),
        (TauCeti.characterDegree ℂ i : ℂ) * TauCeti.irreducibleCharacter ℂ i g) =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        (TauCeti.irreducibleRepresentation ℂ i).character 1 *
          (TauCeti.irreducibleRepresentation ℂ i).character g :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [TauCeti.character_irreducibleRepresentation, TauCeti.irreducibleCharacter_one]
  rw [hlhs, hcol]
  by_cases hg : g = 1
  · subst hg
    have hc : IsConj (1 : G) (1 : G)⁻¹ := inv_one (G := G).symm ▸ IsConj.refl (1 : G)
    rw [ite_eq_left hc, ite_eq_left rfl]
  · have hnc : ¬ IsConj (1 : G) g⁻¹ := by
      rw [isConj_iff]; rintro ⟨c, hc⟩
      exact hg (inv_eq_one.mp (by simpa using hc.symm))
    rw [ite_eq_right hnc, ite_eq_right hg]

/-- **One-step upward monotonicity of power covering**: if `V : FDRep ℂ G` has positive dimension
and `V.character` covers `Irr(G)` at exponent `e`, then `V.character` also covers `Irr(G)` at
exponent `e + 1`. -/
theorem IsPowerCovering.succ_of_fdRep {G : Type u} [Group G] [Fintype G] {V : FDRep ℂ G}
    (hV : 0 < Module.finrank ℂ V) {e : ℕ} (he : IsPowerCovering V.character e) :
    IsPowerCovering V.character (e + 1) := by
  classical
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let X : Fin (Nat.card (ConjClasses G)) → FDRep ℂ G :=
    fun i ↦ FDRep.of (TauCeti.irreducibleRepresentation ℂ i)
  rw [isPowerCovering_iff]
  intro ψ hψ
  obtain ⟨d, σ, hσ, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hψ
  let W : FDRep ℂ G := FDRep.of σ
  have hW_pos : 0 < Module.finrank ℂ W := by simpa [W] using hσ.finrank_pos
  have hpair_W : ∀ i,
      (Nat.card G : ℂ)⁻¹ *
          ∑ g : G, (TauCeti.irreducibleCharacter ℂ i g * V.character g) * σ.character g⁻¹ =
        (Module.finrank ℂ (W ⟶ X i ⊗ V) : ℂ) := fun i ↦ by
    simpa [W, X, FDRep.char_tensor] using
      FDRep.scalar_product_char_eq_finrank_equivariant W (X i ⊗ V)
  have hsum_deg :
      ((∑ i : Fin (Nat.card (ConjClasses G)),
          TauCeti.characterDegree ℂ i * Module.finrank ℂ (W ⟶ X i ⊗ V) : ℕ) : ℂ) =
        ((Module.finrank ℂ V * Module.finrank ℂ W : ℕ) : ℂ) := by
    have hpair_symm : ∀ i, (Module.finrank ℂ (W ⟶ X i ⊗ V) : ℂ) = _ := fun i ↦ (hpair_W i).symm
    push_cast
    simp_rw [hpair_symm]
    calc ∑ i, (TauCeti.characterDegree ℂ i : ℂ) *
            ((Nat.card G : ℂ)⁻¹ *
              ∑ g : G, (TauCeti.irreducibleCharacter ℂ i g * V.character g) * σ.character g⁻¹)
        = (Nat.card G : ℂ)⁻¹ *
            ∑ g : G,
              (∑ i, (TauCeti.characterDegree ℂ i : ℂ) * TauCeti.irreducibleCharacter ℂ i g) *
                (V.character g * σ.character g⁻¹) := by
          have hpull : ∀ i : Fin (Nat.card (ConjClasses G)),
              (TauCeti.characterDegree ℂ i : ℂ) *
                ((Nat.card G : ℂ)⁻¹ *
                  ∑ g : G, (TauCeti.irreducibleCharacter ℂ i g * V.character g) * σ.character g⁻¹) =
              (Nat.card G : ℂ)⁻¹ *
                ∑ g : G, (TauCeti.characterDegree ℂ i : ℂ) *
                  ((TauCeti.irreducibleCharacter ℂ i g * V.character g) * σ.character g⁻¹) :=
            fun i ↦ by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun g _ ↦ by ring
          simp_rw [hpull]
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (Nat.card G : ℂ)⁻¹ *
            ((Nat.card G : ℂ) * (V.character 1 * σ.character (1 : G)⁻¹)) := by
          congr 1
          have hterm : ∀ g : G,
              (∑ i, (TauCeti.characterDegree ℂ i : ℂ) * TauCeti.irreducibleCharacter ℂ i g) *
                (V.character g * σ.character g⁻¹) =
              if g = 1 then (Nat.card G : ℂ) * (V.character 1 * σ.character (1 : G)⁻¹) else 0 :=
            fun g ↦ by
              rw [sum_characterDegree_mul_irreducibleCharacter g]
              split_ifs with hg
              · subst hg; rfl
              · exact zero_mul _
          simp_rw [hterm]
          rw [Finset.sum_ite_eq' Finset.univ (1 : G), ite_eq_left (Finset.mem_univ _)]
      _ = (Module.finrank ℂ V : ℂ) * (Module.finrank ℂ W : ℂ) := by
          have hG_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
          rw [inv_mul_cancel_left₀ hG_ne, inv_one, FDRep.char_one, Representation.char_one]
  have hex_i : ∃ i₀ : Fin (Nat.card (ConjClasses G)), 0 < Module.finrank ℂ (W ⟶ X i₀ ⊗ V) := by
    by_contra! hall0
    have h0 : (∑ i : Fin (Nat.card (ConjClasses G)),
        TauCeti.characterDegree ℂ i * Module.finrank ℂ (W ⟶ X i ⊗ V)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [Nat.eq_zero_of_le_zero (hall0 i), mul_zero]
    exact (Nat.mul_pos hV hW_pos).ne' (Nat.cast_injective (h0 ▸ hsum_deg).symm)
  obtain ⟨i₀, hi₀⟩ := hex_i
  have hXi₀_mem : TauCeti.irreducibleCharacter ℂ i₀ ∈
      TauCeti.irreducibleConstituents ℂ (V.tensorPower e).character := by
    rw [character_tensorPower_eq_pow, he]; exact TauCeti.irreducibleCharacter_mem ℂ i₀
  let m : Fin (Nat.card (ConjClasses G)) → ℕ :=
    fun i ↦ Module.finrank ℂ (Representation.IntertwiningMap (V.tensorPower e).ρ
      (TauCeti.irreducibleRepresentation ℂ i))
  have hm_pos : 0 < m i₀ :=
    finrank_intertwiningMap_pos_of_mem_irreducibleConstituents (V.tensorPower e) hXi₀_mem
  have hexp_e := TauCeti.character_eq_sum_nsmul_irreducibleCharacter (V.tensorPower e)
  have hsum_W :
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, V.character g ^ (e + 1) * σ.character g⁻¹ =
        ((∑ i, m i * Module.finrank ℂ (W ⟶ X i ⊗ V) : ℕ) : ℂ) := by
    have hpt : ∀ g : G, V.character g ^ (e + 1) * σ.character g⁻¹ =
        ∑ i, (m i : ℂ) *
          ((TauCeti.irreducibleCharacter ℂ i g * V.character g) * σ.character g⁻¹) := fun g ↦ by
      rw [pow_succ, ← FDRep.char_tensorPower, hexp_e, Finset.sum_apply, Finset.sum_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, nsmul_eq_mul, m]; ring
    simp_rw [hpt]
    rw [Finset.sum_comm, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hpair_W i, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by ring
  rw [hsum_W]
  refine Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ?_)
  exact (Nat.mul_pos hm_pos hi₀).trans_le
    (Finset.single_le_sum (f := fun i ↦ m i * Module.finrank ℂ (W ⟶ X i ⊗ V))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))

/-- **Upward monotonicity of power covering** for characters of positive-dimensional complex
representations: if `IsPowerCovering V.character e` and `e ≤ n`, then
`IsPowerCovering V.character n`. -/
theorem IsPowerCovering.mono_of_fdRep {G : Type u} [Group G] [Fintype G] {V : FDRep ℂ G}
    (hV : 0 < Module.finrank ℂ V) {e n : ℕ} (he : IsPowerCovering V.character e) (hle : e ≤ n) :
    IsPowerCovering V.character n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => simpa using he
  | succ k ih => exact ih.succ_of_fdRep hV

/-- **Upward monotonicity of power covering** for any irreducible complex character `χ ∈ Irr(G)`:
if `IsPowerCovering χ e` and `e ≤ n`, then `IsPowerCovering χ n`. -/
theorem IsPowerCovering.mono_of_mem_irreducibleCharacters {G : Type u} [Group G] [Fintype G]
    {χ : G → ℂ} (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ G) {e n : ℕ}
    (he : IsPowerCovering χ e) (hle : e ≤ n) :
    IsPowerCovering χ n := by
  obtain ⟨d, ρ, hρ, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hχ
  let V : FDRep ℂ G := FDRep.of ρ
  exact IsPowerCovering.mono_of_fdRep (V := V) (by simpa [V] using hρ.finrank_pos) he hle

/-- On a nontrivial finite group `G`, the `0`-th power `χ ^ 0 = 1` never covers `Irr(G)`. -/
theorem not_isPowerCovering_zero_of_nontrivial {G : Type u} [Group G] [Fintype G] [Nontrivial G]
    (χ : G → ℂ) :
    ¬ IsPowerCovering χ 0 := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  intro h0
  rw [IsPowerCovering, pow_zero] at h0
  have htriv : (1 : G → ℂ) ∈ TauCeti.irreducibleCharacters ℂ G := by
    have hchar : (Representation.trivial ℂ G ℂ).character = 1 := funext fun _ ↦ by simp
    exact hchar ▸ TauCeti.character_mem_irreducibleCharacters _
  have hcard1 : Nat.card (TauCeti.irreducibleConstituents ℂ (1 : G → ℂ)) = 1 :=
    TauCeti.card_irreducibleConstituents_of_mem htriv
  rw [h0, TauCeti.card_irreducibleCharacters] at hcard1
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hmk_ne : ConjClasses.mk g ≠ ConjClasses.mk (1 : G) := fun heq ↦ by
    obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq)
    exact hg (mul_left_cancel ((mul_inv_eq_one.mp hc).trans (mul_one c).symm))
  let _ : Finite (ConjClasses G) := Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  have : Nontrivial (ConjClasses G) := ⟨⟨ConjClasses.mk g, ConjClasses.mk 1, hmk_ne⟩⟩
  have hgt : 1 < Nat.card (ConjClasses G) := Finite.one_lt_card
  omega

end PowerCovering

/-! ### Section 3: Covering Exponent and Character Covering Number -/

section CoveringNumber

/-- The **covering exponent** `e(χ)` of `χ : G → ℂ` on a finite group `G`: the smallest positive
integer `n` such that `c(χ ^ n) = Irr(G)` (`IsPowerCovering χ n`), defined via `sInf` on `ℕ`.
When such a positive `n` exists (e.g., whenever `Z(χ) = 1` by Miller's theorem), `coveringExponent`
attains a positive power-covering exponent; see `coveringExponent_pos_of_exists` and
`isPowerCovering_coveringExponent_of_exists`. -/
noncomputable def coveringExponent {G : Type u} [Group G] [Fintype G] (χ : G → ℂ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ IsPowerCovering χ n}

/-- Defining formula for `coveringExponent`. -/
theorem coveringExponent_def {G : Type u} [Group G] [Fintype G] (χ : G → ℂ) :
    coveringExponent χ = sInf {n : ℕ | 0 < n ∧ IsPowerCovering χ n} :=
  (rfl)

/-- The **character covering number** of a finite group `G`: the maximum of `coveringExponent χ`
over all faithful irreducible complex characters `χ ∈ Irr(G)`, defined via `sSup` on `ℕ`. -/
noncomputable def characterCoveringNumber (G : Type u) [Group G] [Fintype G] : ℕ :=
  sSup (coveringExponent '' {χ ∈ TauCeti.irreducibleCharacters ℂ G | IsFaithfulCharacter χ})

/-- Defining formula for `characterCoveringNumber`. -/
theorem characterCoveringNumber_def (G : Type u) [Group G] [Fintype G] :
    characterCoveringNumber G =
      sSup (coveringExponent '' {χ ∈ TauCeti.irreducibleCharacters ℂ G | IsFaithfulCharacter χ}) :=
  (rfl)

/-- Guarded positivity of `coveringExponent`: if some positive power of `χ` covers `Irr(G)`, then
`0 < coveringExponent χ`. -/
theorem coveringExponent_pos_of_exists {G : Type u} [Group G] [Fintype G] {χ : G → ℂ}
    (hex : ∃ n : ℕ, 0 < n ∧ IsPowerCovering χ n) :
    0 < coveringExponent χ :=
  (Nat.sInf_mem (s := {n : ℕ | 0 < n ∧ IsPowerCovering χ n}) hex).1

/-- Guarded attainment of `coveringExponent`: if some positive power of `χ` covers `Irr(G)`, then
`IsPowerCovering χ (coveringExponent χ)`. -/
theorem isPowerCovering_coveringExponent_of_exists {G : Type u} [Group G] [Fintype G] {χ : G → ℂ}
    (hex : ∃ n : ℕ, 0 < n ∧ IsPowerCovering χ n) :
    IsPowerCovering χ (coveringExponent χ) :=
  (Nat.sInf_mem (s := {n : ℕ | 0 < n ∧ IsPowerCovering χ n}) hex).2

/-- Upper-bound lemma for `coveringExponent`: any positive covering exponent `n` satisfies
`coveringExponent χ ≤ n`. -/
theorem coveringExponent_le_of_isPowerCovering {G : Type u} [Group G] [Fintype G] {χ : G → ℂ}
    {n : ℕ} (hn : 0 < n) (hcov : IsPowerCovering χ n) :
    coveringExponent χ ≤ n :=
  Nat.sInf_le ⟨hn, hcov⟩

/-- Complex conjugation preserves `coveringExponent`. -/
@[simp]
theorem coveringExponent_star {G : Type u} [Group G] [Fintype G] (χ : G → ℂ) :
    coveringExponent (star χ) = coveringExponent χ := by
  simp only [coveringExponent_def, isPowerCovering_star_iff]

/-- If `χ` already covers `Irr(G)` at exponent `1`, then `coveringExponent χ = 1`. -/
theorem coveringExponent_eq_one_of_isPowerCovering {G : Type u} [Group G] [Fintype G] {χ : G → ℂ}
    (h1 : IsPowerCovering χ 1) :
    coveringExponent χ = 1 :=
  le_antisymm (coveringExponent_le_of_isPowerCovering Nat.one_pos h1)
    (coveringExponent_pos_of_exists ⟨1, Nat.one_pos, h1⟩)

/-- Exact evaluation of `coveringExponent χ` for an irreducible complex character `χ ∈ Irr(G)` and
`2 ≤ m`: if `χ ^ m` covers `Irr(G)` while `χ ^ (m - 1)` does not, then `coveringExponent χ = m`. -/
theorem coveringExponent_eq_of_isPowerCovering_of_not_pred {G : Type u} [Group G] [Fintype G]
    {χ : G → ℂ} (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ G) {m : ℕ} (hm : 2 ≤ m)
    (hcov : IsPowerCovering χ m) (hnot : ¬ IsPowerCovering χ (m - 1)) :
    coveringExponent χ = m := by
  have hm_pos : 0 < m := by omega
  apply le_antisymm (coveringExponent_le_of_isPowerCovering hm_pos hcov)
  by_contra! hlt
  exact hnot ((isPowerCovering_coveringExponent_of_exists ⟨m, hm_pos, hcov⟩)
    |>.mono_of_mem_irreducibleCharacters hχ (by omega))

/-- **Master group-covering criterion**: for any finite group `G` and integer `m ≥ 2`, if every
faithful irreducible complex character `χ` satisfies `IsPowerCovering χ m` and at least one
faithful irreducible complex character fails `IsPowerCovering χ (m - 1)`, then
`characterCoveringNumber G = m`. -/
theorem characterCoveringNumber_eq_of_forall_of_exists {G : Type u} [Group G] [Fintype G] {m : ℕ}
    (hm : 2 ≤ m)
    (h_upper : ∀ χ ∈ TauCeti.irreducibleCharacters ℂ G, IsFaithfulCharacter χ →
      IsPowerCovering χ m)
    (h_witness : ∃ χ ∈ TauCeti.irreducibleCharacters ℂ G,
      IsFaithfulCharacter χ ∧ ¬ IsPowerCovering χ (m - 1)) :
    characterCoveringNumber G = m := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let S : Set (G → ℂ) := {χ ∈ TauCeti.irreducibleCharacters ℂ G | IsFaithfulCharacter χ}
  have hS_fin : S.Finite :=
    (Set.toFinite (TauCeti.irreducibleCharacters ℂ G)).subset fun _ h ↦ h.1
  have hbdd : BddAbove (coveringExponent '' S) := (hS_fin.image coveringExponent).bddAbove
  obtain ⟨χ₀, hχ₀_irr, hχ₀_faith, hχ₀_not⟩ := h_witness
  have hχ₀_mem : χ₀ ∈ S := ⟨hχ₀_irr, hχ₀_faith⟩
  have hχ₀_eq : coveringExponent χ₀ = m :=
    coveringExponent_eq_of_isPowerCovering_of_not_pred hχ₀_irr hm
      (h_upper χ₀ hχ₀_irr hχ₀_faith) hχ₀_not
  rw [characterCoveringNumber_def]
  refine le_antisymm (csSup_le ⟨_, χ₀, hχ₀_mem, rfl⟩ ?_) (hχ₀_eq ▸ le_csSup hbdd ⟨χ₀, hχ₀_mem, rfl⟩)
  rintro _ ⟨χ, ⟨hχ_irr, hχ_faith⟩, rfl⟩
  exact coveringExponent_le_of_isPowerCovering (by omega) (h_upper χ hχ_irr hχ_faith)

/-- **Simple-group covering-number criterion**: on a finite simple group `G`, for `2 ≤ m`, if
every nontrivial irreducible complex character `χ ≠ 1` satisfies `IsPowerCovering χ m` and some
nontrivial irreducible complex character fails `IsPowerCovering χ (m - 1)`, then
`characterCoveringNumber G = m`. -/
theorem characterCoveringNumber_eq_of_isSimpleGroup (G : Type u) [Group G] [Fintype G]
    [IsSimpleGroup G] {m : ℕ} (hm : 2 ≤ m)
    (h_upper : ∀ χ ∈ TauCeti.irreducibleCharacters ℂ G, χ ≠ 1 → IsPowerCovering χ m)
    (h_witness : ∃ χ ∈ TauCeti.irreducibleCharacters ℂ G,
      χ ≠ 1 ∧ ¬ IsPowerCovering χ (m - 1)) :
    characterCoveringNumber G = m := by
  refine characterCoveringNumber_eq_of_forall_of_exists hm
    (fun χ hχ hfaith ↦ h_upper χ hχ
      ((isFaithfulCharacter_iff_ne_one_of_isSimpleGroup G hχ).mp hfaith)) ?_
  obtain ⟨χ, hχ, hne, hnot⟩ := h_witness
  exact ⟨χ, hχ, (isFaithfulCharacter_iff_ne_one_of_isSimpleGroup G hχ).mpr hne, hnot⟩

end CoveringNumber

/-! ### Section 4: Concrete Non-Degenerate Benchmark on `Equiv.Perm (Fin 3)` (`S₃`) -/

section PermFinThreeBenchmark

private noncomputable def signCharPermFinThree : Equiv.Perm (Fin 3) → ℂ :=
  (FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin 3))).character

private noncomputable def stdCharPermFinThree : Equiv.Perm (Fin 3) → ℂ :=
  (TauCeti.standardRepresentation ℂ (Fin 3)).character

private theorem signCharPermFinThree_mem_irreducibleCharacters :
    signCharPermFinThree ∈ TauCeti.irreducibleCharacters ℂ (Equiv.Perm (Fin 3)) :=
  FDRep.character_mem_irreducibleCharacters _

private theorem stdCharPermFinThree_mem_irreducibleCharacters :
    stdCharPermFinThree ∈ TauCeti.irreducibleCharacters ℂ (Equiv.Perm (Fin 3)) := by
  have := TauCeti.isIrreducible_standardRepresentation_fin_three (k := ℂ) (by norm_num)
  exact TauCeti.character_mem_irreducibleCharacters _

private theorem trivCharPermFinThree_mem_irreducibleCharacters :
    (1 : Equiv.Perm (Fin 3) → ℂ) ∈ TauCeti.irreducibleCharacters ℂ (Equiv.Perm (Fin 3)) := by
  have hchar : (Representation.trivial ℂ (Equiv.Perm (Fin 3)) ℂ).character = 1 :=
    funext fun _ ↦ by simp
  exact hchar ▸ TauCeti.character_mem_irreducibleCharacters _

private theorem signCharPermFinThree_apply (σ : Equiv.Perm (Fin 3)) :
    signCharPermFinThree σ = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
  rw [signCharPermFinThree, FDRep.char_ofLinearCharacter, TauCeti.coe_signLinearCharacter_apply]

private theorem signCharPermFinThree_ne_one : signCharPermFinThree ≠ 1 := fun h ↦ by
  have hswap := congrFun h (Equiv.swap 0 1)
  rw [signCharPermFinThree_apply, Pi.one_apply, Equiv.Perm.sign_swap (by decide)] at hswap
  norm_num at hswap

private theorem not_isFaithfulCharacter_signCharPermFinThree :
    ¬ IsFaithfulCharacter signCharPermFinThree := by
  rw [isFaithfulCharacter_iff]; push Not
  refine ⟨finRotate 3, ?_, by decide⟩
  have hrot : Equiv.Perm.sign (finRotate 3) = 1 := by decide
  rw [signCharPermFinThree_apply, signCharPermFinThree_apply, hrot, map_one]

private theorem signCharPermFinThree_pow_mem_irreducibleCharacters (n : ℕ) :
    signCharPermFinThree ^ n ∈ TauCeti.irreducibleCharacters ℂ (Equiv.Perm (Fin 3)) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hpow : signCharPermFinThree ^ (k + k) = 1 := funext fun σ ↦ by
      rw [Pi.pow_apply, Pi.one_apply, signCharPermFinThree_apply, ← two_mul, pow_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    exact hpow ▸ trivCharPermFinThree_mem_irreducibleCharacters
  · have hpow : signCharPermFinThree ^ (2 * k + 1) = signCharPermFinThree := funext fun σ ↦ by
      rw [Pi.pow_apply, pow_add, pow_one, pow_mul, signCharPermFinThree_apply]
      have hsq : (((Equiv.Perm.sign σ : ℤ) : ℂ) ^ 2) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      rw [hsq, one_pow, one_mul]
    rw [hpow]
    exact signCharPermFinThree_mem_irreducibleCharacters

/-- Concrete illustration of why `characterCoveringNumber` restricts to faithful irreducible
characters on non-simple groups: on `Equiv.Perm (Fin 3)`, the sign character is a nontrivial
non-faithful irreducible character whose positive powers never cover `Irr(S₃)`. -/
theorem exists_nontrivial_nonfaithful_irreducibleCharacter_perm_fin_three :
    ∃ χ ∈ TauCeti.irreducibleCharacters ℂ (Equiv.Perm (Fin 3)),
      χ ≠ 1 ∧ ¬ IsFaithfulCharacter χ ∧ ∀ n : ℕ, ¬ IsPowerCovering χ n := by
  refine ⟨signCharPermFinThree, signCharPermFinThree_mem_irreducibleCharacters,
    signCharPermFinThree_ne_one, not_isFaithfulCharacter_signCharPermFinThree, fun n hcov ↦ ?_⟩
  rw [IsPowerCovering, TauCeti.irreducibleConstituents_eq_singleton_of_mem
    (signCharPermFinThree_pow_mem_irreducibleCharacters n)] at hcov
  have h1 := Set.mem_singleton_iff.mp (hcov.symm ▸ trivCharPermFinThree_mem_irreducibleCharacters)
  have h2 := Set.mem_singleton_iff.mp (hcov.symm ▸ signCharPermFinThree_mem_irreducibleCharacters)
  exact signCharPermFinThree_ne_one (h2.trans h1.symm)

private theorem stdCharPermFinThree_values :
    stdCharPermFinThree 1 = 2 ∧ stdCharPermFinThree (Equiv.swap 0 1) = 0 ∧
      stdCharPermFinThree (Equiv.swap 1 2) = 0 ∧ stdCharPermFinThree (Equiv.swap 0 2) = 0 ∧
      stdCharPermFinThree (finRotate 3) = -1 ∧ stdCharPermFinThree (finRotate 3)⁻¹ = -1 := by
  have eval_at : ∀ σ : Equiv.Perm (Fin 3), stdCharPermFinThree σ =
      ((Finset.univ.filter fun x : Fin 3 ↦ σ x = x).card : ℂ) - 1 := fun σ ↦ by
    rw [stdCharPermFinThree, TauCeti.char_standardRepresentation, TauCeti.char_ofMulAction]
    congr 1; rw [Nat.card_eq_fintype_card]
    have hcard : Fintype.card (MulAction.fixedBy (Fin 3) σ) =
        (Finset.univ.filter fun x : Fin 3 ↦ σ x = x).card :=
      Fintype.card_ofFinset (p := MulAction.fixedBy (Fin 3) σ)
        (Finset.univ.filter fun x : Fin 3 ↦ σ x = x) fun x ↦ by
          simp [MulAction.mem_fixedBy, Equiv.Perm.smul_def]
    exact congrArg Nat.cast hcard
  have hc1 : (Finset.univ.filter fun x : Fin 3 ↦ (1 : Equiv.Perm (Fin 3)) x = x).card = 3 := by
    decide
  have hc2 : (Finset.univ.filter fun x : Fin 3 ↦ Equiv.swap 0 1 x = x).card = 1 := by decide
  have hc3 : (Finset.univ.filter fun x : Fin 3 ↦ Equiv.swap 1 2 x = x).card = 1 := by decide
  have hc4 : (Finset.univ.filter fun x : Fin 3 ↦ Equiv.swap 0 2 x = x).card = 1 := by decide
  have hc5 : (Finset.univ.filter fun x : Fin 3 ↦ finRotate 3 x = x).card = 0 := by decide
  have hc6 : (Finset.univ.filter fun x : Fin 3 ↦ (finRotate 3)⁻¹ x = x).card = 0 := by decide
  exact ⟨by rw [eval_at, hc1]; norm_num, by rw [eval_at, hc2]; norm_num,
    by rw [eval_at, hc3]; norm_num, by rw [eval_at, hc4]; norm_num,
    by rw [eval_at, hc5]; norm_num, by rw [eval_at, hc6]; norm_num⟩

private theorem stdCharPermFinThree_sq :
    stdCharPermFinThree ^ 2 = 1 + signCharPermFinThree + stdCharPermFinThree := by
  obtain ⟨h1, hs01, hs12, hs02, hr, hrinv⟩ := stdCharPermFinThree_values
  funext σ; simp only [Pi.pow_apply, Pi.add_apply, Pi.one_apply, signCharPermFinThree_apply]
  rcases Equiv.Perm.fin_three_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h1, map_one]; norm_num
  · rw [hs01, Equiv.Perm.sign_swap (by decide)]; norm_num
  · rw [hs12, Equiv.Perm.sign_swap (by decide)]; norm_num
  · rw [hs02, Equiv.Perm.sign_swap (by decide)]; norm_num
  · have hrot : Equiv.Perm.sign (finRotate 3) = 1 := by decide
    rw [hr, hrot]; norm_num
  · have hrot : Equiv.Perm.sign (finRotate 3)⁻¹ = 1 := by decide
    rw [hrinv, hrot]; norm_num

private theorem card_conjClasses_perm_fin_three_le :
    Nat.card (ConjClasses (Equiv.Perm (Fin 3))) ≤ 3 := by
  let f : Fin 3 → ConjClasses (Equiv.Perm (Fin 3)) :=
    ![ConjClasses.mk 1, ConjClasses.mk (Equiv.swap 0 1), ConjClasses.mk (finRotate 3)]
  have hsurj : Function.Surjective f := fun C ↦ by
    obtain ⟨σ, rfl⟩ := ConjClasses.exists_rep C
    rcases Equiv.Perm.fin_three_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨1, ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨Equiv.swap 0 2, by decide⟩)⟩
    · exact ⟨1, ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨Equiv.swap 1 2, by decide⟩)⟩
    · exact ⟨2, rfl⟩
    · exact ⟨2, ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨Equiv.swap 0 1, by decide⟩)⟩
  exact (Nat.card_le_card_of_surjective f hsurj).trans (by rw [Nat.card_fin])

private theorem irreducibleCharacters_perm_fin_three_eq :
    TauCeti.irreducibleCharacters ℂ (Equiv.Perm (Fin 3)) =
      {1, signCharPermFinThree, stdCharPermFinThree} := by
  classical
  let _ : Invertible (Nat.card (Equiv.Perm (Fin 3)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hsub : ({1, signCharPermFinThree, stdCharPermFinThree} :
      Set (Equiv.Perm (Fin 3) → ℂ)) ⊆
      TauCeti.irreducibleCharacters ℂ (Equiv.Perm (Fin 3)) := by
    rintro χ (rfl | rfl | rfl)
    · exact trivCharPermFinThree_mem_irreducibleCharacters
    · exact signCharPermFinThree_mem_irreducibleCharacters
    · exact stdCharPermFinThree_mem_irreducibleCharacters
  have h1_ne_std : (1 : Equiv.Perm (Fin 3) → ℂ) ≠ stdCharPermFinThree := fun h ↦ by
    have hval := congrFun h 1
    rw [Pi.one_apply, stdCharPermFinThree_values.1] at hval; norm_num at hval
  have hsgn_ne_std : signCharPermFinThree ≠ stdCharPermFinThree := fun h ↦ by
    have hval := congrFun h 1
    rw [signCharPermFinThree_apply, map_one, stdCharPermFinThree_values.1] at hval; norm_num at hval
  let S : Set (Equiv.Perm (Fin 3) → ℂ) := {1, signCharPermFinThree, stdCharPermFinThree}
  have hS_ncard : S.ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [signCharPermFinThree_ne_one.symm, h1_ne_std]),
      Set.ncard_pair hsgn_ne_std]
  have hIrr_ncard : (TauCeti.irreducibleCharacters ℂ (Equiv.Perm (Fin 3))).ncard ≤ 3 := by
    rw [← Nat.card_coe_set_eq, TauCeti.card_irreducibleCharacters]
    exact card_conjClasses_perm_fin_three_le
  exact (Set.eq_of_subset_of_ncard_le hsub (hIrr_ncard.trans (by rw [hS_ncard]))).symm

private theorem mem_faithful_irreducibleCharacters_perm_fin_three_iff
    {χ : Equiv.Perm (Fin 3) → ℂ} :
    (χ ∈ TauCeti.irreducibleCharacters ℂ (Equiv.Perm (Fin 3)) ∧ IsFaithfulCharacter χ) ↔
      χ = stdCharPermFinThree := by
  rw [irreducibleCharacters_perm_fin_three_eq]
  constructor
  · rintro ⟨rfl | rfl | rfl, hfaith⟩
    · exact absurd hfaith not_isFaithfulCharacter_one
    · exact absurd hfaith not_isFaithfulCharacter_signCharPermFinThree
    · rfl
  · rintro rfl
    let V : FDRep ℂ (Equiv.Perm (Fin 3)) := FDRep.of (TauCeti.standardRepresentation ℂ (Fin 3))
    exact ⟨Or.inr (Or.inr rfl), (isFaithfulCharacter_character_iff V).mpr
      (by rw [FDRep.of_ρ']; exact TauCeti.standardRepresentation_injective (by decide))⟩

/-- **Character covering number of `S₃`**: `characterCoveringNumber (Equiv.Perm (Fin 3)) = 2`.
The unique faithful irreducible character is the two-dimensional standard character `χ_std`,
which fails to cover `Irr(S₃)` at exponent `1` and covers all three irreducible characters
`1`, `sgn`, and `χ_std` at exponent `2` via `χ_std ^ 2 = 1 + sgn + χ_std`. -/
theorem characterCoveringNumber_perm_fin_three :
    characterCoveringNumber (Equiv.Perm (Fin 3)) = 2 := by
  let _ : Invertible (Nat.card (Equiv.Perm (Fin 3)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hcov2 : IsPowerCovering stdCharPermFinThree 2 := by
    let V1 : FDRep ℂ (Equiv.Perm (Fin 3)) :=
      FDRep.of (Representation.trivial ℂ (Equiv.Perm (Fin 3)) ℂ)
    let V2 : FDRep ℂ (Equiv.Perm (Fin 3)) :=
      FDRep.ofLinearCharacter (TauCeti.signLinearCharacter ℂ (Fin 3))
    let V3 : FDRep ℂ (Equiv.Perm (Fin 3)) := FDRep.of (TauCeti.standardRepresentation ℂ (Fin 3))
    have hV1 : V1.character = 1 := funext fun _ ↦ by simp [V1]
    have hV2 : V2.character = signCharPermFinThree := rfl
    have hV3 : V3.character = stdCharPermFinThree := rfl
    have hadd12 : V1.character + V2.character = (V1 ⊞ V2).character := (FDRep.char_biprod _ _).symm
    rw [IsPowerCovering, stdCharPermFinThree_sq, ← hV1, ← hV2, ← hV3, hadd12,
      TauCeti.irreducibleConstituents_add_character, ← hadd12,
      TauCeti.irreducibleConstituents_add_character, hV1, hV2, hV3,
      TauCeti.irreducibleConstituents_eq_singleton_of_mem
        trivCharPermFinThree_mem_irreducibleCharacters,
      TauCeti.irreducibleConstituents_eq_singleton_of_mem
        signCharPermFinThree_mem_irreducibleCharacters,
      TauCeti.irreducibleConstituents_eq_singleton_of_mem
        stdCharPermFinThree_mem_irreducibleCharacters,
      irreducibleCharacters_perm_fin_three_eq]
    ext χ; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]; tauto
  have hnot1 : ¬ IsPowerCovering stdCharPermFinThree 1 := fun h1 ↦ by
    rw [IsPowerCovering, pow_one, TauCeti.irreducibleConstituents_eq_singleton_of_mem
      stdCharPermFinThree_mem_irreducibleCharacters] at h1
    have hmem := Set.mem_singleton_iff.mp (h1.symm ▸ trivCharPermFinThree_mem_irreducibleCharacters)
    have hval := congrFun hmem 1
    rw [Pi.one_apply, stdCharPermFinThree_values.1] at hval; norm_num at hval
  refine characterCoveringNumber_eq_of_forall_of_exists (by decide) (fun χ hχ hfaith ↦ ?_)
    ⟨stdCharPermFinThree, stdCharPermFinThree_mem_irreducibleCharacters,
      (mem_faithful_irreducibleCharacters_perm_fin_three_iff.mpr rfl).2, hnot1⟩
  rwa [mem_faithful_irreducibleCharacters_perm_fin_three_iff.mp ⟨hχ, hfaith⟩]

end PermFinThreeBenchmark

end Papers.arxiv_2402_10467
