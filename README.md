# Kaplansky's sixth conjecture

We prove Kaplansky's sixth conjecture, which states that
for a finite-dimensional semisimple Hopf algebra $H$ over an algebraically closed field of characteristic zero and every simple $H$-module $V$, 
the dimension of $V$ divides the dimension of $H$.

## Original paper

1goddogr, *Kaplansky's sixth conjecture*, final theorem of §7.

- Original release: [Journal-of-1goddogr](https://github.com/1g0dd0gr/Journal-of-1goddogr/releases/tag/kaplanskys_sixth_conjecture_v1) (December 12, 2026)
- Hexagon: [2612.01429v1](https://hexagonmath.org/2612.01429v1)

The formalization has one comparison target, `kaplanskys_sixth_conjecture`.

## Build

The project uses [Lean 4.37.1](lean-toolchain). The dependency revisions are
pinned in [lake-manifest.json](lake-manifest.json).

```sh
lake exe cache get
lake build Challenge Solution
```

[Challenge.lean](Challenge.lean) states the theorem using only Mathlib.
The single `sorry` marks the proof to be supplied.
[Solution.lean](Solution.lean) proves the same statement without importing Challenge.lean.
Run `lake build LeanK6` to include the supplementary results.

For a local comparison, run `lake comparator --config comparator.json`
in a separate clean checkout on Linux with Bubblewrap enabled.


## Correspondence with the paper

The table links the 21 numbered results to declarations in the proof.
Lemma 3.2 has two parts. The last row gives the reduction used in
[the unconditional theorem](Solution.lean).

| Result | Subject | Lean declaration |
| --- | --- | --- |
| Lemma 2.1 | Reduction of the ground field | [`lemma_2_1`](LeanK6/Algebra/GroundFieldReduction.lean#L46) |
| Lemma 3.1 | Rank bound for free submodules | [`lemma_3_1`](LeanK6/ColoredSpheres/AlgebraObjects.lean#L106) |
| Lemma 3.2(i) | Stability of the Jacobson radical | [`lemma_3_2_1`](LeanK6/ColoredSpheres/AlgebraObjects.lean#L98) |
| Lemma 3.2(ii) | Existence of a nonzero invariant | [`lemma_3_2_2`](LeanK6/ColoredSpheres/InvariantHomology/Finite.lean#L43) |
| Proposition 3.3 | Finite generation and finiteness over invariants | [`proposition_3_3_graded`](LeanK6/ColoredSpheres/InvariantHomology/Finite.lean#L318) |
| Lemma 3.4 | Local freeness and separability | [`lemma_3_4`](LeanK6/ColoredSpheres/InvariantHomology/Stalk.lean#L130) |
| Proposition 3.5 | Vanishing of the Hochschild cokernel in high multidegree | [`proposition_3_5`](LeanK6/ColoredSpheres/InvariantHomology/HomologyBound.lean#L50) |
| Lemma 4.1 | Parallel transport of canonical harmonic forms | [`full_statement`](LeanK6/Moduli/Stacks/StacksOverSchemes/Main.lean#L36) |
| Lemma 4.2 | Descent of forms to quotient blocks | [`lemma_4_2_contents`](LeanK6/Rigidity/BoundaryForms/Contents.lean#L107) |
| Lemma 4.3 | Cyclic identity and Hochschild cocycle from the pentagon | [`lemma_4_3`](LeanK6/Rigidity/Pentagon/Identity.lean#L51) |
| Proposition 4.4 | Vanishing on four-point restrictions | [`proposition_4_4_strata`](LeanK6/Rigidity/BoundaryForms/Strata.lean#L87) |
| Theorem 4.5 | Cohomological rigidity for large multiplicities | [`theorem_4_5`](LeanK6/Rigidity/Boundary/CohomologicalRigidity.lean#L160) |
| Proposition 4.6 | Algebraic units as braid eigenvalues | [`proposition_4_6`](LeanK6/Rigidity/Monodromy/Eigenvalues.lean#L107) |
| Lemma 5.1 | Integral values of framed links | [`objects_of_spectrum`](LeanK6/LinkInvariants/IntegralLinkValues.lean#L173) |
| Lemma 5.2 | Complete contractions of structural tensors | [`contractions_of_link_values`](LeanK6/InvariantTensors/Contractions/CompleteContractions.lean#L231) |
| Lemma 5.3 | Integral lattices for finite tuples of tensors | [`finite_lattices`](LeanK6/InvariantTensors/TensorLattice/InvariantLattices.lean#L42) |
| Lemma 5.4 | Additive norms on morphism spaces | [`lemma_5_4_of_elementary`](LeanK6/InvariantTensors/IntegralBases.lean#L196) |
| Lemma 6.1 | Norms under the forgetful functor | [`lemma_6_1`](LeanK6/TensorNorms/FusionNorms/General.lean#L346) |
| Lemma 6.2 | A norm estimate for a quotient of a word | [`lemma_6_2`](LeanK6/TensorNorms/FusionNorms/Lift.lean#L265) |
| Proposition 7.1 | A partial trace inequality using iterates | [`proposition_7_1`](LeanK6/Divisibility/TraceEstimates/Norms.lean#L300) |
| Lemma 7.2 | Nonnegativity of the partial trace norm for words | [`lemma_7_2`](LeanK6/Divisibility/TraceEstimates/Trace.lean#L199) |
| Theorem 7.3 | Divisibility from the local estimates | [`of_sphere_criterion`](LeanK6/Divisibility/Reduction.lean#L25) |

## Credits and license

1goddogr is the formalization author and responsible maintainer.
The Lean project is distributed under [Apache-2.0](LICENSE).
The included [Hironaka sources](vendor/Hironaka/) come from the
[Resolution project](https://github.com/resolutionorg/hironaka).
Their file headers and [original license](vendor/Hironaka.txt)
preserve the upstream credits. 