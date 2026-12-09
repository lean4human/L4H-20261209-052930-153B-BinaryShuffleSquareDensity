import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Instances.Real.Lemmas

/-- A binary word of length `2 * n` is even when both letter counts are even. -/
def BinaryShuffleDensity.IsEven {n : ℕ} (word : Fin (2 * n) → Bool) : Prop :=
  ∀ bit : Bool, Even ((List.ofFn word).count bit)

/-- A mask partitions the positions into two subsequences read in increasing order. -/
def BinaryShuffleDensity.IsShuffleSquare {n : ℕ} (word : Fin (2 * n) → Bool) : Prop :=
  ∃ side : Fin (2 * n) → Bool,
    let positions := List.finRange (2 * n)
    ((positions.filter side).map word) = ((positions.filter fun i => !side i).map word)

/-- The fraction of even binary words of length `2 * n` that are shuffle squares. -/
noncomputable def BinaryShuffleDensity.proportion (n : ℕ) : ℝ := by
  classical
  let words : Finset (Fin (2 * n) → Bool) := Finset.univ
  let evenWords := words.filter (fun word => BinaryShuffleDensity.IsEven (n := n) word)
  let shuffleSquares := evenWords.filter (fun word =>
    BinaryShuffleDensity.IsShuffleSquare (n := n) word)
  exact (shuffleSquares.card : ℝ) / (evenWords.card : ℝ)

/-- He, Huang, Nam and Thaper, Conjecture 1.5 of arXiv:2109.12455v1, §1, p. 2. -/
def wishpool_target_prop : Prop :=
  Filter.Tendsto BinaryShuffleDensity.proportion Filter.atTop (nhds (1 : ℝ))
