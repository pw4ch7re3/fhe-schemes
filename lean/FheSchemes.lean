-- Root of the `FheSchemes` library. Imports every module so `lake build` checks everything.
import FheSchemes.Common.Centered
import FheSchemes.Common.Rounding
import FheSchemes.Common.NegacyclicRing
import FheSchemes.Lattice.Encoding.Defs
import FheSchemes.Lattice.Encoding.Correctness
import FheSchemes.Lattice.LWE.Defs
import FheSchemes.Lattice.LWE.Algorithms
import FheSchemes.Lattice.LWE.Correctness
import FheSchemes.Lattice.RLWE.Defs
import FheSchemes.Lattice.RLWE.Algorithms
import FheSchemes.Lattice.RLWE.Correctness
