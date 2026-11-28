import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fin.VecNotation

/-!
# Candidate (A): binary α + Kelly-strategyproofness is impossible for majoritarian rules (4 candidates)

Universe of candidates: `Fin 4`. A tournament is a Bool-valued relation `T a b` ("a beats b") with exactly one
direction for every pair of distinct candidates and no loops (`IsTour`). A majoritarian choice rule `F S T` picks a set of
winners from agenda `S` given the majority tournament `T`; only `T` restricted to `S` may matter (`restrict`).

The axioms are exactly those of `attempts/socialchoice/sclib/tournament_rules.py` (variable agendas S ⊆ Fin 4):
* `sub`, `nonempty`: F S T is a nonempty subset of S (for nonempty S);
* `restrict`:        F S T depends only on T restricted to S (majoritarian on the agenda);
* `neutral`:         relabelling candidates by a permutation σ relabels the winners;
* `bqr`:             two-candidate agendas have a single winner (binary quasi-resoluteness);
* `binAlpha`:        if x ∈ F(S−y) and F({x,y}) = {x}, then F(S) ⊆ F(S−y)  (Holliday et al.'s binary α);
* `kellySP`:         single-edge Kelly-strategyproofness (Brandt–Geist): no voter whose ranking puts a above b can
                     obtain a Kelly-better outcome by reversing the majority edge a → b.
A linear ranking is an injective rank function `r : Fin 4 → ℕ` (smaller rank = better).

`no_rule` : no rule satisfies all of these. The proof follows `f1-binalpha-kelly/WRITEUP.md` step by step.
-/

namespace KellyBinAlpha

abbrev Alt := Fin 4

/-- `T` is a tournament on the universe: irreflexive, and for distinct `a b` exactly one of `T a b`, `T b a` holds.
(Irreflexivity added after the Gemini review, 2026-11-28; it only shrinks the class of `T` the axioms quantify
over, so `no_rule` becomes, if anything, stronger.) -/
def IsTour (T : Alt → Alt → Bool) : Prop := (∀ a, T a a = false) ∧ ∀ a b, a ≠ b → T a b = !T b a

instance (T : Alt → Alt → Bool) : Decidable (IsTour T) := by unfold IsTour; infer_instance

/-- Relabel the candidates of `T` by `σ`. -/
def relabel (σ : Equiv.Perm Alt) (T : Alt → Alt → Bool) : Alt → Alt → Bool :=
  fun a b => T (σ.symm a) (σ.symm b)

/-- Reverse the majority edge between `a` and `b`. -/
def flip (T : Alt → Alt → Bool) (a b : Alt) : Alt → Alt → Bool :=
  fun x y => if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then !T x y else T x y

/-- A voter with rank function `r` strictly prefers `Z` to `Y` under Kelly's extension. -/
def kellyBetter (r : Alt → ℕ) (Z Y : Finset Alt) : Prop :=
  Z ≠ Y ∧ ∀ z ∈ Z, ∀ y ∈ Y, z = y ∨ r z < r y

instance (r : Alt → ℕ) (Z Y : Finset Alt) : Decidable (kellyBetter r Z Y) := by
  unfold kellyBetter; infer_instance

structure Axioms (F : Finset Alt → (Alt → Alt → Bool) → Finset Alt) : Prop where
  sub : ∀ S T, IsTour T → F S T ⊆ S
  nonempty : ∀ S T, IsTour T → S.Nonempty → (F S T).Nonempty
  restrict : ∀ S T T', IsTour T → IsTour T' → (∀ a ∈ S, ∀ b ∈ S, T a b = T' a b) → F S T = F S T'
  neutral : ∀ (σ : Equiv.Perm Alt) S T, IsTour T →
    F (S.map σ.toEmbedding) (relabel σ T) = (F S T).map σ.toEmbedding
  bqr : ∀ S T, IsTour T → S.card = 2 → (F S T).card = 1
  binAlpha : ∀ S T x y, IsTour T → y ∈ S → x ∈ F (S.erase y) T → F {x, y} T = {x} →
    F S T ⊆ F (S.erase y) T
  kellySP : ∀ S T a b (r : Alt → ℕ), IsTour T → a ∈ S → b ∈ S → T a b = true →
    Function.Injective r → r a < r b → ¬ kellyBetter r (F S (flip T a b)) (F S T)

/-- The tournament T* on {0,1,2,3}: 0→1, 0→2, 1→2, 1→3, 2→3, 3→0. -/
def Tstar : Alt → Alt → Bool := fun a b =>
  decide ((a, b) ∈ ([(0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 0)] : List (Alt × Alt)))

/-- Concrete permutations (given with their inverses). -/
def c012 : Equiv.Perm Alt := ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩   -- 0→1→2→0
def c023 : Equiv.Perm Alt := ⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩   -- 0→2→3→0
def c013 : Equiv.Perm Alt := ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩   -- 0→1→3→0
def s12 : Equiv.Perm Alt := ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩    -- swap 1 2
def rot : Equiv.Perm Alt := ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩    -- 0→1→2→3→0

theorem isTour_relabel (σ : Equiv.Perm Alt) (T : Alt → Alt → Bool) (hT : IsTour T) :
    IsTour (relabel σ T) := by
  exact ⟨fun a => hT.1 (σ.symm a), fun a b hab => hT.2 _ _ (fun h => hab (σ.symm.injective h))⟩

theorem no_rule : ¬ ∃ F, Axioms F := by
  rintro ⟨F, h⟩
  have hT : IsTour Tstar := by decide
  -- transfer along a relabelling: F (σ S) T' = σ (F S T) when relabel σ T agrees with T' on σ S
  have transfer : ∀ (σ : Equiv.Perm Alt) S S' T T', IsTour T → IsTour T' → S.map σ.toEmbedding = S' →
      (∀ a ∈ S', ∀ b ∈ S', relabel σ T a b = T' a b) → F S' T' = (F S T).map σ.toEmbedding := by
    intro σ S S' T T' hT hT' hS hag
    rw [← h.neutral σ S T hT, hS]
    exact (h.restrict S' _ _ (isTour_relabel σ T hT) hT' hag).symm
  -- invariance under an automorphism of T on S
  have inv : ∀ (σ : Equiv.Perm Alt) S T, IsTour T → S.map σ.toEmbedding = S →
      (∀ a ∈ S, ∀ b ∈ S, relabel σ T a b = T a b) → (F S T).map σ.toEmbedding = F S T :=
    fun σ S T hT hS hag => (transfer σ S S T T hT hT hS hag).symm
  -- Step T2: the two-candidate election {0,1} (0 beats 1) has a single winner
  have h01 : F {0, 1} Tstar = {0} ∨ F {0, 1} Tstar = {1} := by
    have hs := h.sub {0, 1} Tstar hT
    have hc := h.bqr {0, 1} Tstar hT (by decide)
    revert hs hc
    generalize F {0, 1} Tstar = Y
    revert Y
    decide
  -- F {0,2} T* and F {1,2} T* are the images of F {0,1} T* (0 beats 2 and 1 beats 2 in T*)
  have h02 : F {0, 2} Tstar = (F {0, 1} Tstar).map s12.toEmbedding :=
    transfer s12 {0, 1} {0, 2} Tstar Tstar hT hT (by decide) (by decide)
  have h12 : F {1, 2} Tstar = (F {0, 1} Tstar).map c012.toEmbedding :=
    transfer c012 {0, 1} {1, 2} Tstar Tstar hT hT (by decide) (by decide)
  -- 3-cycles: neutrality forces the whole agenda
  have cyc : ∀ (σ : Equiv.Perm Alt) (S : Finset Alt) T, IsTour T → S.map σ.toEmbedding = S →
      (∀ a ∈ S, ∀ b ∈ S, relabel σ T a b = T a b) →
      (∀ Y : Finset Alt, Y ⊆ S → Y.Nonempty → Y.map σ.toEmbedding = Y → Y = S) → S.Nonempty →
      F S T = S := by
    intro σ S T hT hS hag hY hne
    exact hY _ (h.sub S T hT) (h.nonempty S T hT hne) (inv σ S T hT hS hag)
  have S4ne : ({0, 1, 2, 3} : Finset Alt).Nonempty := by decide
  rcases h01 with h0 | h1
  · ------------------------------------------------------------ case (i): majority rule on pairs
    have e02 : F {0, 2} Tstar = {0} := by rw [h02, h0]; decide
    have c023f : F {0, 2, 3} Tstar = {0, 2, 3} :=
      cyc c023 {0, 2, 3} Tstar hT (by decide) (by decide) (by decide) (by decide)
    have c013f : F {0, 1, 3} Tstar = {0, 1, 3} :=
      cyc c013 {0, 1, 3} Tstar hT (by decide) (by decide) (by decide) (by decide)
    -- binary α with y = 1, x = 0 and with y = 2, x = 0
    have a1 : F {0, 1, 2, 3} Tstar ⊆ {0, 2, 3} := by
      have := h.binAlpha {0, 1, 2, 3} Tstar 0 1 hT (by decide)
        (by rw [show ({0, 1, 2, 3} : Finset Alt).erase 1 = {0, 2, 3} by decide, c023f]; decide) h0
      rwa [show ({0, 1, 2, 3} : Finset Alt).erase 1 = {0, 2, 3} by decide, c023f] at this
    have a2 : F {0, 1, 2, 3} Tstar ⊆ {0, 1, 3} := by
      have := h.binAlpha {0, 1, 2, 3} Tstar 0 2 hT (by decide)
        (by rw [show ({0, 1, 2, 3} : Finset Alt).erase 2 = {0, 1, 3} by decide, c013f]; decide) e02
      rwa [show ({0, 1, 2, 3} : Finset Alt).erase 2 = {0, 1, 3} by decide, c013f] at this
    have hY : F {0, 1, 2, 3} Tstar = {0} ∨ F {0, 1, 2, 3} Tstar = {3} ∨ F {0, 1, 2, 3} Tstar = {0, 3} := by
      have hne := h.nonempty {0, 1, 2, 3} Tstar hT S4ne
      revert a1 a2 hne
      generalize F {0, 1, 2, 3} Tstar = Y
      revert Y
      decide
    -- the three single-edge reversals of T*
    have hT1 : IsTour (flip Tstar 0 1) := by decide
    have hT2 : IsTour (flip Tstar 2 3) := by decide
    have hT3 : IsTour (flip Tstar 0 2) := by decide
    have W1 : F {0, 1, 2, 3} (flip Tstar 0 1) = {1} ∨ F {0, 1, 2, 3} (flip Tstar 0 1) = {0, 2, 3} ∨
        F {0, 1, 2, 3} (flip Tstar 0 1) = {0, 1, 2, 3} := by
      have hi := inv c023 {0, 1, 2, 3} (flip Tstar 0 1) hT1 (by decide) (by decide)
      have hs := h.sub {0, 1, 2, 3} (flip Tstar 0 1) hT1
      have hne := h.nonempty {0, 1, 2, 3} (flip Tstar 0 1) hT1 S4ne
      revert hi hs hne
      generalize F {0, 1, 2, 3} (flip Tstar 0 1) = W
      revert W
      decide
    have W2 : F {0, 1, 2, 3} (flip Tstar 2 3) = {2} ∨ F {0, 1, 2, 3} (flip Tstar 2 3) = {0, 1, 3} ∨
        F {0, 1, 2, 3} (flip Tstar 2 3) = {0, 1, 2, 3} := by
      have hi := inv c013 {0, 1, 2, 3} (flip Tstar 2 3) hT2 (by decide) (by decide)
      have hs := h.sub {0, 1, 2, 3} (flip Tstar 2 3) hT2
      have hne := h.nonempty {0, 1, 2, 3} (flip Tstar 2 3) hT2 S4ne
      revert hi hs hne
      generalize F {0, 1, 2, 3} (flip Tstar 2 3) = W
      revert W
      decide
    have W3 : F {0, 1, 2, 3} (flip Tstar 0 2) = (F {0, 1, 2, 3} Tstar).map rot.toEmbedding :=
      transfer rot {0, 1, 2, 3} {0, 1, 2, 3} Tstar (flip Tstar 0 2) hT hT3 (by decide) (by decide)
    have sp := fun a b r ha hb hab hr hlt =>
      h.kellySP {0, 1, 2, 3} Tstar a b r hT ha hb hab hr hlt
    rcases hY with hY | hY | hY
    · -- F(T*) = {0}: reversing 2 → 3 is a manipulation, whatever F(T* with 2→3 reversed) is
      rcases W2 with hW | hW | hW
      · exact sp 2 3 ![2, 3, 0, 1] (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [hW, hY]; decide)
      · exact sp 2 3 ![3, 1, 0, 2] (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [hW, hY]; decide)
      · exact sp 2 3 ![3, 2, 0, 1] (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [hW, hY]; decide)
    · -- F(T*) = {3}: reversing 0 → 1 is a manipulation
      rcases W1 with hW | hW | hW
      · exact sp 0 1 ![0, 1, 3, 2] (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [hW, hY]; decide)
      · exact sp 0 1 ![0, 3, 1, 2] (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [hW, hY]; decide)
      · exact sp 0 1 ![0, 1, 2, 3] (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [hW, hY]; decide)
    · -- F(T*) = {0,3}: reversing 0 → 2 gives an isomorphic copy with winners {0,1}
      exact sp 0 2 ![1, 0, 2, 3] (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [W3, hY]; decide)
  · ------------------------------------------------------------ case (ii): minority rule on pairs
    have e02 : F {2, 0} Tstar = {2} := by
      rw [show ({2, 0} : Finset Alt) = {0, 2} by decide, h02, h1]; decide
    have e12 : F {1, 2} Tstar = {2} := by rw [h12, h1]; decide
    have hL : F {0, 1, 2} Tstar ⊆ {2} := by
      have := h.binAlpha {0, 1, 2} Tstar 2 0 hT (by decide)
        (by rw [show ({0, 1, 2} : Finset Alt).erase 0 = {1, 2} by decide, e12]; decide) e02
      rwa [show ({0, 1, 2} : Finset Alt).erase 0 = {1, 2} by decide, e12] at this
    have hL' : F {0, 1, 2} Tstar = {2} := by
      have hne := h.nonempty {0, 1, 2} Tstar hT (by decide)
      revert hL hne
      generalize F {0, 1, 2} Tstar = Y
      revert Y
      decide
    have hT3 : IsTour (flip Tstar 0 2) := by decide
    have hC : F {0, 1, 2} (flip Tstar 0 2) = {0, 1, 2} :=
      cyc c012 {0, 1, 2} (flip Tstar 0 2) hT3 (by decide) (by decide) (by decide) (by decide)
    exact h.kellySP {0, 1, 2} Tstar 0 2 ![0, 1, 2, 3] hT (by decide) (by decide) (by decide) (by decide)
      (by decide) (by rw [hC, hL']; decide)

end KellyBinAlpha

#print axioms KellyBinAlpha.no_rule
