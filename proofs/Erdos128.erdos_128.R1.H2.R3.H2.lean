import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3
import Mathlib

/-!
Step Erdos128.erdos_128.R1.H2.R3.H2: hypothesis H2 of reduction Erdos128.erdos_128.R1.H2.R3.

For a finite simple graph and a finite vertex set `S`, twice the number of edges of the subgraph
induced on `S` equals the sum over `v ∈ S` of the number of neighbours of `v` inside `S`: the
handshake lemma for induced subgraphs. The parent reduction Erdos128.erdos_128.R1 already proves
exactly this statement as its lemma `two_mul_induce` (degree sum of the induced graph, then a
bijection between the induced neighbour set of `v` and the vertices of `S` adjacent to `v`),
so the step is that lemma applied to the given graph and vertex set.
-/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R3.H2 := by
  intro V _ _ G _ S
  exact OMA.R_Erdos128_erdos_128_R1.two_mul_induce G S
