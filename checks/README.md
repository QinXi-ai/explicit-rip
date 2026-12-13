# Finite checks

[Home](../README.md) · [Proof replay](../docs/README.md) · [Recorded results](../formal/evidence/finite.json)

Run from the repository root with Python 3.10 or later. The recorded environment uses Python 3.12 and NumPy 2.3.5.

```sh
python -m pip install numpy
python reproduce.py --finite
```

For a fresh JSON report, choose a new file and run `python -X utf8 checks/check_rip.py --report work/finite.json`. The [runner](check_rip.py) records the input hashes, versions, timings and full output. Leave Python assertions enabled.

| Script | What it checks |
| --- | --- |
| [Parameters](check_explicit_rip_parameters.py) | Integer thresholds, dimensions, exponents, sign encoding and precision queries |
| [Slope sampler](check_slope_sampler.py) | Rates, field arithmetic and small grids |
| [Tensor construction](check_tensor_end_to_end.py) | An exact small algebraic example and a sparse null vector |
| [Tensor frame](check_tensor_frame.py) | Gram identities, masked operators and a noncommuting example |
| [Single line](check_sharp_line_support.py) | Partitions, moments and equality constraints |
| [Local estimates](check_v3_local_audit.py) | Affine subspaces and moment bounds |
| [Slope estimates](check_v3_slope_audit.py) | Conditional lists and interpolation |
| [Frame estimates](check_v3_frame_audit.py) | Signed supports, flips and finite towers |
| [Global estimates](check_v3_global_audit.py) | Signed cross terms and the quotient construction |

Each script can also run on its own, for example `python checks/check_tensor_end_to_end.py`. Small examples check identities. The asymptotic claim depends on the proof.
