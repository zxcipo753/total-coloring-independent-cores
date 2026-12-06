# Total coloring beyond an independent set

Qian Peng (corresponding author) and Peiwei Wu, December 7, 2026. [Preprint PDF](https://github.com/zxcipo753/total-coloring-independent-cores/releases/download/v1.0.1/total-coloring-independent-cores.pdf) · [TeX source](total-coloring-independent-cores.tex) · [Verification source release](https://github.com/zxcipo753/total-coloring-independent-cores/releases/tag/v1.0.1)

Let A be an independent set in a finite simple graph G of maximum degree d, and let H = G − A. The paper proves the following bounds on the number of colors needed for a total coloring.

| Hypothesis on H | Range for the d + 2 bound | Range in which the construction makes A monochromatic |
| --- | --- | --- |
| Pseudoforest, including arbitrary trees and odd unicyclic components | All d | d ≥ 4 |
| Maximum degree at most two | All d | All d |
| Subcubic and bipartite | All d | d ≥ 6 |
| Subcubic, with a matching covering all degree-three vertices | All d, using the cited preprint at six | d ≥ 7 |
| Arbitrary subcubic graph | d ≥ 8, also d ≤ 5 classically and d = 6 by the cited preprint | d ≥ 8 |
| Single-hub cycle bouquets with hub leaves and successive odd cycle grafts | All d | d ≥ 5 |

The fan insertion lemma allows several markers at a vertex and accounts for the slack and multiplicity at each neighbor. Sharing a dummy endpoint forces disjoint lists. The Sylvester certificate handles every degree-seven host with that cubic core. The general degree-seven case for bridged subcubic cores without a covering matching remains open. The pseudoforest and bipartite constructions work directly at six. The separate result used for other degree-six hosts is by Peiwei Wu and Qian Peng. [Degree-six preprint](https://hexagonmath.org/pdf/2612.00547v2)

For a prescribed proper labeling into four, six, or seven colors, the deletion theorem uses a palette of size d + s, with s = 2, 3, or 3 respectively. Below d = k − s, an extension within that palette exists exactly when the labeling uses at most d + s distinct colors.

The paper also gives regular Class 2 examples distinguishing the two all-degree core classes, an exact vertex-palette minimum of m + 1 on a family of 2m-regular tripartite graphs, and fixed-vertex-color extension theorems under an edge or matching deletion hypothesis.

## Reproduce the checks

Use CPython on macOS or Linux. The release was checked with CPython 3.13.5, in one process, using only the Python standard library. The verifier uses assertions. Run it with optimization disabled.

~~~sh
python3 -I -S -B verify_all.py
python3 -I -S -B verify_all.py --full-n8
~~~

The default command checks the finite graph constructions, the Sylvester insertion margins, the sharp vertex-palette construction for 2 ≤ m ≤ 32, and 5,965 six-label extensions. The second command also enumerates every eligible graph and label partition of orders seven and eight. It independently searches for a four-edge coloring, solves each six-label extension, and checks the returned edge colors against the original graph and labels.

| Six-label inputs | Passed |
| --- | ---: |
| Exhaustive, orders 1 through 6 | 4,973 |
| Exhaustive, order 7 | 58,758 |
| Exhaustive, order 8 | 1,061,602 |
| Supplementary inputs, with overlaps | 992 |
| Total | 1,126,325 |

Labels are identified up to global renaming. Partitions related by a graph automorphism may still be counted separately. The exhaustive subtotal is 1,125,333. The general W6 assertion remains a conjecture. The infinite total-coloring results are proved in the manuscript. The finite checks validate the prescribed constructions and census.

Each command prints its numerical results, elapsed time, peak resident memory and the SHA-256 of its canonical result object. The release measurements and full census fingerprints are in [verification.json](verification.json). Check file integrity with the manifest.

~~~sh
shasum -a 256 -c SHA256SUMS
~~~

## Source map

| Files | Contents |
| --- | --- |
| fan_core.py | Multigraph fan operations, path covers, odd-cycle roots, cubic Sylvester certificate, cactus constructions and six-label enumeration |
| core_coloring.py, bipartite_fan.py | Subcubic bipartite and pseudoforest constructions, matching and edge-coloring primitives |
| linear_core.py, shore_coloring.py, tripartite_core.py | Paths and cycles, shore matchings, and overlapping-matching constructions |
| weak_extension.py | Edge and matching deletion, forbidden-color lists and fixed-label extension |
| core_examples.py, shore_examples.py, vertex_palette.json | Host generators, independent coloring checks, obstructions, and examples attaining the palette bound |
| verify_all.py | Serial verification entry point |

To typeset the paper, run the following command from this directory.

~~~sh
tectonic total-coloring-independent-cores.tex
~~~

The manuscript and figures are licensed under CC BY 4.0. The verification software and data are licensed under MIT. [License](LICENSE)
