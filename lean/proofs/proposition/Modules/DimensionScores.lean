import WeightedCodes

namespace CoordinateCube

open Set Finset Filter Topology
open scoped Classical BigOperators

noncomputable def score (q r : ℕ) : ℝ := (r:ℝ)/(q:ℝ)^r


end CoordinateCube
