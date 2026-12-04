# Prove2Me release tools

The checked-in declaration graph and sketch data are historical inputs from
FQFP commit `0e354ce6dc12288391d9c1092cbb92b083b53d3d` (Lean 4.34.0).
The release generators read source at `d6bfac12d15bc59fcc5f90206ac3312da602eb3d`
(Lean 4.33.1), the platform-compatible revision used by the recorded payloads.

Set `FQFP_P2M_SOURCE` to that source checkout or place the checkout in
`tools/p2m/source`. The generators resolve the snapshot paths relative to their
own files. The extractor writes fresh graphs under `scratch/p2m/`.

The CQM signature and type dump tools operate on the current measurement and
explicit dagger-bicone interfaces. Create `artifacts/data/`, then run the
Lean scripts from the FQFP root. The declaration names and signatures in old
platform payloads describe their original version.

The original audit and its published payloads remain in this directory.
