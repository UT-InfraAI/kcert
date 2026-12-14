
### kernelbench_conv1d

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 67 | n/a | conv1d.weight |  | 24576 | 0 | 0 | 0 | 0 | 8.26e-07 | yes |
| 67 | 20261025 | x | l1 | 268435456 | 10 | 0 | 0 | 0 | 5.94e-09 | yes |
| 67 | 20261026 | x | l1 | 268435456 | 10 | 0 | 0 | 0 | 5.94e-09 | yes |
| 67 | 20261027 | x | l1 | 268435456 | 10 | 0 | 0 | 0 | 5.94e-09 | no |
| 67 | 20261154 | x | l1 | 268435456 | 10 | 0 | 0 | 0 | 3.61e-09 | yes |

### kernelbench_conv_standard

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 76 | n/a | conv1d.weight |  | 24576 | 0 | 0 | 0 | 0 | 8.26e-07 | yes |
| 76 | 20261026 | x | l1 | 2147450880 | 69 | 0 | 0 | 0 | 3.49e-10 | no |
| 76 | 20261027 | x | l1 | 2147450880 | 71 | 0 | 0 | 0 | 3.49e-10 | no |
| 76 | 20261154 | x | l1 | 2147450880 | 60 | 0 | 0 | 0 | 1.16e-10 | no |
| 50 | n/a | conv1.weight |  | 34848 | 0 | 0 | 0 | 0 | 6.01e-07 | yes |
| 50 | n/a | conv1.bias |  | 96 | 0 | 0 | 0 | 0 | 2.41e-05 | yes |
| 50 | 20261026 | x | l1 | 38535168 | 0 | 0 | 0 | 0 | 7.3e-08 | no |
| 50 | 20261027 | x | l1 | 38535168 | 0 | 0 | 0 | 0 | 7.3e-08 | no |
| 50 | 20261154 | x | l1 | 38535168 | 2 | 0 | 0 | 0 | 4.02e-08 | no |
| 54 | n/a | conv3d.weight |  | 5184 | 0 | 0 | 0 | 0 | 1.27e-06 | yes |
| 54 | 20261026 | x | l1 | 12582912 | 0 | 0 | 0 | 0 | 8.65e-08 | yes |
| 54 | 20261027 | x | l1 | 12582912 | 0 | 0 | 0 | 0 | 8.65e-08 | yes |
| 54 | 20261154 | x | l1 | 12582912 | 1 | 0 | 0 | 0 | 7.65e-08 | no |
| 55 | n/a | conv2d.weight |  | 73728 | 0 | 0 | 0 | 0 | 3.53e-07 | yes |
| 55 | 20261026 | x | l1 | 268435456 | 8 | 0 | 0 | 0 | 4.31e-09 | yes |
| 55 | 20261027 | x | l1 | 268435456 | 9 | 0 | 0 | 0 | 4.31e-09 | yes |
| 55 | 20261154 | x | l1 | 268435456 | 11 | 0 | 0 | 0 | 3.49e-10 | no |
| 56 | n/a | conv2d.weight |  | 286720 | 0 | 0 | 0 | 0 | 1.74e-07 | yes |
| 56 | 20261026 | x | l1 | 67108864 | 2 | 0 | 0 | 0 | 5.94e-09 | yes |
| 56 | 20261027 | x | l1 | 67108864 | 3 | 0 | 0 | 0 | 5.94e-09 | yes |
| 56 | 20261154 | x | l1 | 67108864 | 3 | 0 | 0 | 0 | 2.5e-08 | no |
| 59 | n/a | conv3d.weight |  | 1728 | 0 | 0 | 0 | 0 | 9.27e-06 | yes |
| 59 | 20261026 | x | l1 | 31457280 | 2 | 0 | 0 | 0 | 8.65e-08 | yes |
| 59 | 20261027 | x | l1 | 31457280 | 2 | 0 | 0 | 0 | 8.65e-08 | yes |
| 59 | 20261154 | x | l1 | 31457280 | 2 | 0 | 0 | 0 | 7.65e-08 | no |
| 60 | n/a | conv3d.weight |  | 20160 | 0 | 0 | 0 | 0 | 6.45e-07 | yes |
| 60 | 20261026 | x | l1 | 12582912 | 0 | 0 | 0 | 0 | 8.65e-08 | yes |
| 60 | 20261027 | x | l1 | 12582912 | 0 | 0 | 0 | 0 | 8.65e-08 | yes |
| 60 | 20261154 | x | l1 | 12582912 | 1 | 0 | 0 | 0 | 7.65e-08 | no |
| 62 | n/a | conv2d.weight |  | 92160 | 0 | 0 | 0 | 0 | 2.23e-07 | yes |
| 62 | 20261026 | x | l1 | 67108864 | 2 | 0 | 0 | 0 | 5.94e-09 | yes |
| 62 | 20261027 | x | l1 | 67108864 | 3 | 0 | 0 | 0 | 5.94e-09 | yes |
| 62 | 20261154 | x | l1 | 67108864 | 3 | 0 | 0 | 0 | 2.5e-08 | no |
| 63 | n/a | conv2d.weight |  | 18432 | 0 | 0 | 0 | 0 | 9.54e-07 | yes |
| 63 | 20261026 | x | l1 | 268435456 | 11 | 0 | 0 | 0 | 2.21e-09 | yes |
| 63 | 20261027 | x | l1 | 268435456 | 11 | 0 | 0 | 0 | 2.21e-09 | yes |
| 63 | 20261154 | x | l1 | 268435456 | 11 | 0 | 0 | 0 | 3.61e-09 | no |
| 66 | n/a | conv3d.weight |  | 20160 | 0 | 0 | 0 | 0 | 6.45e-07 | yes |
| 66 | 20261026 | x | l1 | 6291456 | 0 | 0 | 0 | 0 | 1.21e-07 | no |
| 66 | 20261027 | x | l1 | 6291456 | 0 | 0 | 0 | 0 | 3.57e-07 | no |
| 66 | 20261154 | x | l1 | 6291456 | 1 | 0 | 0 | 0 | 7.65e-08 | no |
| 80 | n/a | conv2d.weight |  | 92160 | 0 | 0 | 0 | 0 | 2.23e-07 | yes |
| 80 | 20261026 | x | l1 | 67108864 | 2 | 0 | 0 | 0 | 5.94e-09 | yes |
| 80 | 20261027 | x | l1 | 67108864 | 3 | 0 | 0 | 0 | 5.94e-09 | yes |
| 80 | 20261154 | x | l1 | 67108864 | 3 | 0 | 0 | 0 | 2.5e-08 | no |

### kernelbench_conv_transpose

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 57 | n/a | conv_transpose2d.weight |  | 36864 | 0 | 0 | 0 | 0 | 4.77e-07 | yes |
| 57 | 20261026 | x | l1 | 536870912 | 13 | 0 | 0 | 0 | 4.31e-09 | yes |
| 57 | 20261027 | x | l1 | 536870912 | 15 | 0 | 0 | 0 | 4.31e-09 | yes |
| 57 | 20261154 | x | l1 | 536870912 | 19 | 0 | 0 | 0 | 3.49e-10 | no |
| 64 | n/a | conv1d_transpose.weight |  | 49152 | 0 | 0 | 0 | 0 | 4.32e-07 | yes |
| 64 | 20261026 | x | l1 | 536870912 | 21 | 0 | 0 | 0 | 3.49e-10 | yes |
| 64 | 20261027 | x | l1 | 536870912 | 21 | 0 | 0 | 0 | 3.49e-10 | yes |
| 64 | 20261154 | x | l1 | 536870912 | 14 | 0 | 0 | 0 | 3.14e-09 | no |
| 58 | n/a | conv_transpose3d.weight |  | 53760 | 0 | 0 | 0 | 0 | 2.06e-07 | yes |
| 58 | 20261026 | x | l1 | 16777216 | 0 | 0 | 0 | 0 | 8.65e-08 | yes |
| 58 | 20261027 | x | l1 | 16777216 | 0 | 0 | 0 | 0 | 8.65e-08 | yes |
| 58 | 20261154 | x | l1 | 16777216 | 2 | 0 | 0 | 0 | 7.65e-08 | no |
| 61 | n/a | conv_transpose3d.weight |  | 62208 | 0 | 0 | 0 | 0 | 2.35e-07 | yes |
| 61 | 20261026 | x | l1 | 100663296 | 4 | 0 | 0 | 0 | 5.94e-09 | yes |
| 61 | 20261027 | x | l1 | 100663296 | 5 | 0 | 0 | 0 | 5.94e-09 | yes |
| 61 | 20261154 | x | l1 | 100663296 | 5 | 0 | 0 | 0 | 2.2e-08 | no |
| 70 | n/a | conv_transpose3d.weight |  | 31104 | 0 | 0 | 0 | 0 | 4.5e-07 | yes |
| 70 | 20261026 | x | l1 | 339738624 | 8 | 0 | 0 | 0 | 4.31e-09 | yes |
| 70 | 20261027 | x | l1 | 339738624 | 9 | 0 | 0 | 0 | 4.31e-09 | yes |
| 70 | 20261154 | x | l1 | 339738624 | 13 | 0 | 0 | 0 | 3.49e-10 | no |
| 65 | n/a | conv_transpose2d.weight |  | 86016 | 0 | 0 | 0 | 0 | 2.31e-07 | yes |
| 65 | 20261026 | x | l1 | 134217728 | 5 | 0 | 0 | 0 | 4.31e-09 | yes |
| 65 | 20261027 | x | l1 | 134217728 | 6 | 0 | 0 | 0 | 4.31e-09 | yes |
| 65 | 20261154 | x | l1 | 134217728 | 8 | 0 | 0 | 0 | 2.2e-08 | no |
| 68 | n/a | conv_transpose3d.weight |  | 153600 | 0 | 0 | 0 | 0 | 1.19e-07 | yes |
| 68 | 20261026 | x | l1 | 134217728 | 7 | 0 | 0 | 0 | 5.94e-09 | yes |
| 68 | 20261027 | x | l1 | 134217728 | 7 | 0 | 0 | 0 | 5.94e-09 | yes |
| 68 | 20261154 | x | l1 | 134217728 | 4 | 0 | 0 | 0 | 3.61e-09 | no |
| 69 | n/a | conv_transpose2d.weight |  | 122880 | 0 | 0 | 0 | 0 | 1.88e-07 | yes |
| 69 | 20261026 | x | l1 | 134217728 | 7 | 0 | 0 | 0 | 9.9e-09 | yes |
| 69 | 20261027 | x | l1 | 134217728 | 7 | 0 | 0 | 0 | 9.9e-09 | yes |
| 69 | 20261154 | x | l1 | 134217728 | 4 | 0 | 0 | 0 | 2.11e-08 | no |
| 73 | n/a | conv_transpose3d.weight |  | 27648 | 0 | 0 | 0 | 0 | 3.89e-07 | yes |
| 73 | 20261026 | x | l1 | 33554432 | 1 | 0 | 0 | 0 | 1.9e-08 | yes |
| 73 | 20261027 | x | l1 | 33554432 | 1 | 0 | 0 | 0 | 5.94e-09 | yes |
| 73 | 20261154 | x | l1 | 33554432 | 1 | 0 | 0 | 0 | 2.5e-08 | no |
| 74 | n/a | conv1d_transpose.weight |  | 10240 | 0 | 0 | 0 | 0 | 6.4e-07 | yes |
| 74 | 20261026 | x | l1 | 134217728 | 4 | 0 | 0 | 0 | 5.94e-09 | yes |
| 74 | 20261027 | x | l1 | 134217728 | 4 | 0 | 0 | 0 | 5.94e-09 | yes |
| 74 | 20261154 | x | l1 | 134217728 | 5 | 0 | 0 | 0 | 3.61e-09 | no |
| 77 | n/a | conv_transpose3d.weight |  | 55296 | 0 | 0 | 0 | 0 | 2.04e-07 | yes |
| 77 | 20261026 | x | l1 | 8388608 | 0 | 0 | 0 | 0 | 8.65e-08 | yes |
| 77 | 20261027 | x | l1 | 8388608 | 0 | 0 | 0 | 0 | 8.65e-08 | yes |
| 77 | 20261154 | x | l1 | 8388608 | 0 | 0 | 0 | 0 | 7.65e-08 | no |
| 78 | n/a | conv_transpose2d.weight |  | 21504 | 0 | 0 | 0 | 0 | 4.41e-07 | yes |
| 78 | 20261026 | x | l1 | 134217728 | 5 | 0 | 0 | 0 | 4.31e-09 | yes |
| 78 | 20261027 | x | l1 | 134217728 | 6 | 0 | 0 | 0 | 4.31e-09 | yes |
| 78 | 20261154 | x | l1 | 134217728 | 8 | 0 | 0 | 0 | 2.2e-08 | no |
| 79 | n/a | conv1d_transpose.weight |  | 6144 | 0 | 0 | 0 | 0 | 8.26e-07 | yes |
| 79 | 20261026 | x | l1 | 67108864 | 3 | 0 | 0 | 0 | 5.94e-09 | yes |
| 79 | 20261027 | x | l1 | 67108864 | 3 | 0 | 0 | 0 | 5.94e-09 | yes |
| 79 | 20261154 | x | l1 | 67108864 | 2 | 0 | 0 | 0 | 3.61e-09 | no |
| 81 | n/a | conv_transpose2d.weight |  | 18432 | 0 | 0 | 0 | 0 | 4.77e-07 | yes |
| 81 | 20261026 | x | l1 | 4194304 | 0 | 0 | 0 | 0 | 8.65e-08 | yes |
| 81 | 20261027 | x | l1 | 4194304 | 0 | 0 | 0 | 0 | 8.65e-08 | yes |
| 81 | 20261154 | x | l1 | 4194304 | 0 | 0 | 0 | 0 | 3.57e-07 | no |

### kernelbench_depthwise_separable_conv2d

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 86 | n/a | depthwise.weight |  | 576 | 0 | 0 | 0 | 0 | 0.000924 | yes |
| 86 | n/a | pointwise.weight |  | 8192 | 0 | 0 | 0 | 0 | 1.43e-06 | yes |
| 86 | 20261026 | x | l1 | 268435456 | 11 | 0 | 0 | 0 | 2.21e-09 | yes |
| 86 | 20261026 | depthwise output (pointwise TF32 B operand) |  | 268435456 | 0 | 0 | 0 | 0 | 9.52e-10 | yes |
| 86 | 20261027 | x | l1 | 268435456 | 11 | 0 | 0 | 0 | 2.21e-09 | yes |
| 86 | 20261027 | depthwise output (pointwise TF32 B operand) |  | 268435456 | 0 | 0 | 0 | 0 | 9.52e-10 | yes |
| 86 | 20261154 | x | l1 | 268435456 | 11 | 0 | 0 | 0 | 3.61e-09 | no |
| 86 | 20261154 | depthwise output (pointwise TF32 B operand) |  | 268435456 | 0 | 0 | 0 | 0 | 1.67e-10 | no |

### kernelbench_pointwise_conv2d

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 87 | n/a | conv1d.weight |  | 8192 | 0 | 0 | 0 | 0 | 1.43e-06 | yes |
| 87 | 20261026 | x | l1 | 1073741824 | 30 | 0 | 0 | 0 | 1.98e-09 | yes |
| 87 | 20261027 | x | l1 | 1073741824 | 33 | 0 | 0 | 0 | 1.98e-09 | yes |
| 87 | 20261154 | x | l1 | 1073741824 | 39 | 0 | 0 | 0 | 3.49e-10 | no |

### kernelbench_sdpa

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 97 | 42 | Q | cpu manual_seed(seed); get_inputs() | 536870912 | 25 | 0 | 0 | 0 | 5.96e-08 | yes |
| 97 | 42 | K | cpu manual_seed(seed); get_inputs() | 536870912 | 43 | 0 | 0 | 0 | 5.96e-08 | yes |
| 97 | 42 | V | cpu manual_seed(seed); get_inputs() | 536870912 | 32 | 0 | 0 | 0 | 5.96e-08 | yes |
| 97 | 42 | S*2^-5 (scaled scores; softmax input, not an mma operand) |  | 268435456 | 0 | 0 | 0 | 0 | 6.79 | no |
| 97 | 42 | P = softmax(S*2^-5) (pv A operand) |  | 268435456 | 0 | 0 | 0 | 0 | 0.000788 | no |
| 97 | 731 | Q | cpu manual_seed(seed); get_inputs() | 536870912 | 34 | 0 | 0 | 0 | 5.96e-08 | yes |
| 97 | 731 | K | cpu manual_seed(seed); get_inputs() | 536870912 | 26 | 0 | 0 | 0 | 5.96e-08 | yes |
| 97 | 731 | V | cpu manual_seed(seed); get_inputs() | 536870912 | 44 | 0 | 0 | 0 | 5.96e-08 | yes |
| 97 | 731 | S*2^-5 (scaled scores; softmax input, not an mma operand) |  | 268435456 | 0 | 0 | 0 | 0 | 6.79 | no |
| 97 | 731 | P = softmax(S*2^-5) (pv A operand) |  | 268435456 | 0 | 0 | 0 | 0 | 0.000762 | no |

### kernelbench_split_tf32

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 42 | A | cpu Generator(seed): rand A, rand B | 16777216 | 1 | 0 | 0 | 0 | 5.96e-08 | no |
| 1 | 42 | B | cpu Generator(seed): rand A, rand B | 16777216 | 0 | 0 | 0 | 0 | 5.96e-08 | no |
| 1 | 731 | A | cpu Generator(seed): rand A, rand B | 16777216 | 0 | 0 | 0 | 0 | 5.96e-08 | yes |
| 1 | 731 | B | cpu Generator(seed): rand A, rand B | 16777216 | 1 | 0 | 0 | 0 | 5.96e-08 | no |
| 2 | 42 | A | cpu Generator(seed): rand A, rand B | 16777216 | 1 | 0 | 0 | 0 | 5.96e-08 | no |
| 2 | 42 | B | cpu Generator(seed): rand A, rand B | 33554432 | 0 | 0 | 0 | 0 | 5.96e-08 | no |
| 2 | 731 | A | cpu Generator(seed): rand A, rand B | 16777216 | 0 | 0 | 0 | 0 | 5.96e-08 | yes |
| 2 | 731 | B | cpu Generator(seed): rand A, rand B | 33554432 | 1 | 0 | 0 | 0 | 5.96e-08 | yes |
| 3 | 42 | A | cpu Generator(seed): rand A, rand B | 67108864 | 1 | 0 | 0 | 0 | 5.96e-08 | no |
| 3 | 42 | B | cpu Generator(seed): rand A, rand B | 268435456 | 13 | 0 | 0 | 0 | 5.96e-08 | no |
| 3 | 731 | A | cpu Generator(seed): rand A, rand B | 67108864 | 2 | 0 | 0 | 0 | 5.96e-08 | yes |
| 3 | 731 | B | cpu Generator(seed): rand A, rand B | 268435456 | 14 | 0 | 0 | 0 | 5.96e-08 | yes |
| 6 | 42 | A | cpu Generator(seed): rand A, rand B | 134217728 | 7 | 0 | 0 | 0 | 5.96e-08 | no |
| 6 | 42 | B | cpu Generator(seed): rand A, rand B | 134217728 | 3 | 0 | 0 | 0 | 5.96e-08 | no |
| 6 | 731 | A | cpu Generator(seed): rand A, rand B | 134217728 | 4 | 0 | 0 | 0 | 5.96e-08 | no |
| 6 | 731 | B | cpu Generator(seed): rand A, rand B | 134217728 | 7 | 0 | 0 | 0 | 5.96e-08 | no |
| 7 | 42 | A | cpu Generator(seed): rand A, rand B | 2097152 | 0 | 0 | 0 | 0 | 2.38e-07 | no |
| 7 | 42 | B | cpu Generator(seed): rand A, rand B | 2097152 | 0 | 0 | 0 | 0 | 5.96e-08 | no |
| 7 | 731 | A | cpu Generator(seed): rand A, rand B | 2097152 | 0 | 0 | 0 | 0 | 1.79e-07 | no |
| 7 | 731 | B | cpu Generator(seed): rand A, rand B | 2097152 | 0 | 0 | 0 | 0 | 1.19e-07 | no |
| 9 | 42 | A | cpu Generator(seed): rand A, rand B | 1048576 | 0 | 0 | 0 | 0 | 2.38e-07 | no |
| 9 | 42 | B | cpu Generator(seed): rand A, rand B | 1048576 | 0 | 0 | 0 | 0 | 3.7e-06 | no |
| 9 | 731 | A | cpu Generator(seed): rand A, rand B | 1048576 | 0 | 0 | 0 | 0 | 4.77e-07 | no |
| 9 | 731 | B | cpu Generator(seed): rand A, rand B | 1048576 | 0 | 0 | 0 | 0 | 1.79e-07 | no |
| 10 | 42 | A | cpu Generator(seed): rand A, rand B | 33554432 | 1 | 0 | 0 | 0 | 5.96e-08 | no |
| 10 | 42 | B | cpu Generator(seed): rand A, rand B | 1572864 | 0 | 0 | 0 | 0 | 3.58e-07 | no |
| 10 | 731 | A | cpu Generator(seed): rand A, rand B | 33554432 | 1 | 0 | 0 | 0 | 5.96e-08 | yes |
| 10 | 731 | B | cpu Generator(seed): rand A, rand B | 1572864 | 0 | 0 | 0 | 0 | 7.75e-07 | yes |
| 11 | 42 | A | cpu Generator(seed): rand A, rand B | 268435456 | 10 | 0 | 0 | 0 | 5.96e-08 | no |
| 11 | 42 | B | cpu Generator(seed): rand A, rand B | 196608 | 0 | 0 | 0 | 0 | 6.26e-06 | no |
| 11 | 731 | A | cpu Generator(seed): rand A, rand B | 268435456 | 11 | 0 | 0 | 0 | 5.96e-08 | yes |
| 11 | 731 | B | cpu Generator(seed): rand A, rand B | 196608 | 0 | 0 | 0 | 0 | 1.53e-05 | yes |
| 13 | 42 | A | cpu Generator(seed): rand A, rand B | 16777216 | 0 | 0 | 0 | 0 | 0.000216 | no |
| 13 | 42 | B | cpu Generator(seed): rand A, rand B | 16777216 | 0 | 0 | 0 | 0 | 5.39e-05 | no |
| 13 | 731 | A | cpu Generator(seed): rand A, rand B | 16777216 | 0 | 0 | 0 | 0 | 3.4e-05 | no |
| 13 | 731 | B | cpu Generator(seed): rand A, rand B | 16777216 | 0 | 0 | 0 | 0 | 3.93e-06 | no |
| 16 | 42 | A | cpu Generator(seed): rand A, rand B | 16777216 | 1 | 0 | 0 | 0 | 5.96e-08 | no |
| 16 | 42 | B | cpu Generator(seed): rand A, rand B | 33554432 | 0 | 0 | 0 | 0 | 5.96e-08 | no |
| 16 | 731 | A | cpu Generator(seed): rand A, rand B | 16777216 | 0 | 0 | 0 | 0 | 5.96e-08 | yes |
| 16 | 731 | B | cpu Generator(seed): rand A, rand B | 33554432 | 1 | 0 | 0 | 0 | 5.96e-08 | yes |
| 18 | 42 | A | cpu Generator(seed): rand A, rand B | 16777216 | 1 | 0 | 0 | 0 | 5.96e-08 | no |
| 18 | 42 | B | cpu Generator(seed): rand A, rand B | 33554432 | 0 | 0 | 0 | 0 | 5.96e-08 | no |
| 18 | 731 | A | cpu Generator(seed): rand A, rand B | 16777216 | 0 | 0 | 0 | 0 | 5.96e-08 | yes |
| 18 | 731 | B | cpu Generator(seed): rand A, rand B | 33554432 | 1 | 0 | 0 | 0 | 5.96e-08 | yes |

### kernelbench_l2_tconv: L2 [2, 20, 26, 44, 74, 78, 100]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 2 | n/a | bias |  | 64 | 0 | 0 | 0 | 0 | 0.026 | yes |
| 2 | n/a | conv_transpose.weight |  | 36864 | 0 | 0 | 0 | 0 | 4.77e-07 | yes |
| 2 | n/a | conv_transpose.bias |  | 64 | 0 | 0 | 0 | 0 | 0.000448 | yes |
| 2 | 20261026 | x | l2 | 134217728 | 7 | 0 | 0 | 0 | 4.07e-09 | yes |
| 2 | 20261154 | x | l2 | 134217728 | 8 | 0 | 0 | 0 | 2.97e-08 | yes |
| 20 | n/a | bias |  | 64 | 0 | 0 | 0 | 0 | 0.047 | yes |
| 20 | n/a | conv_transpose.weight |  | 55296 | 0 | 0 | 0 | 0 | 2.04e-07 | yes |
| 20 | n/a | conv_transpose.bias |  | 64 | 0 | 0 | 0 | 0 | 0.000453 | yes |
| 20 | 20261026 | x | l2 | 8388608 | 2 | 0 | 0 | 0 | 2.13e-08 | yes |
| 20 | 20261154 | x | l2 | 8388608 | 2 | 0 | 0 | 0 | 3.92e-08 | yes |
| 26 | n/a | bias |  | 64 | 0 | 0 | 0 | 0 | 0.047 | yes |
| 26 | n/a | conv_transpose.weight |  | 55296 | 0 | 0 | 0 | 0 | 2.04e-07 | yes |
| 26 | n/a | conv_transpose.bias |  | 64 | 0 | 0 | 0 | 0 | 0.000453 | yes |
| 26 | 20261026 | x | l2 | 16777216 | 1 | 0 | 0 | 0 | 4.06e-08 | yes |
| 26 | 20261154 | x | l2 | 16777216 | 0 | 0 | 0 | 0 | 3.55e-08 | yes |
| 44 | n/a | conv_transpose.weight |  | 73728 | 0 | 0 | 0 | 0 | 2.49e-07 | yes |
| 44 | n/a | conv_transpose.bias |  | 128 | 0 | 0 | 0 | 0 | 0.000258 | yes |
| 44 | 20261026 | x | l2 | 16777216 | 3 | 0 | 0 | 0 | 2.13e-08 | yes |
| 44 | 20261154 | x | l2 | 16777216 | 3 | 0 | 0 | 0 | 3.92e-08 | yes |
| 74 | n/a | multiplier |  | 32 | 0 | 0 | 0 | 0 | 0.0351 | yes |
| 74 | n/a | conv_transpose.weight |  | 13824 | 0 | 0 | 0 | 0 | 3.89e-07 | yes |
| 74 | n/a | conv_transpose.bias |  | 32 | 0 | 0 | 0 | 0 | 0.00198 | yes |
| 74 | 20261026 | x | l2 | 4194304 | 1 | 0 | 0 | 0 | 2.27e-07 | yes |
| 74 | 20261154 | x | l2 | 4194304 | 0 | 0 | 0 | 0 | 2.29e-07 | yes |
| 78 | n/a | conv_transpose.weight |  | 256000 | 0 | 0 | 0 | 0 | 9.2e-08 | yes |
| 78 | n/a | conv_transpose.bias |  | 64 | 0 | 0 | 0 | 0 | 3.62e-05 | yes |
| 78 | 20261026 | x | l2 | 16777216 | 3 | 0 | 0 | 0 | 2.13e-08 | yes |
| 78 | 20261154 | x | l2 | 16777216 | 3 | 0 | 0 | 0 | 3.92e-08 | yes |
| 100 | n/a | conv_transpose.weight |  | 221184 | 0 | 0 | 0 | 0 | 1.4e-07 | yes |
| 100 | n/a | conv_transpose.bias |  | 128 | 0 | 0 | 0 | 0 | 0.00026 | yes |
| 100 | 20261026 | x | l2 | 56623104 | 4 | 0 | 0 | 0 | 1.8e-08 | yes |
| 100 | 20261154 | x | l2 | 56623104 | 4 | 0 | 0 | 0 | 3.92e-08 | yes |

### kernelbench_l2_gemm_groupnorm: L2 [37, 88, 94]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 37 | n/a | bias |  | 4096 | 0 | 0 | 0 | 0 | 9.78e-05 | yes |
| 37 | n/a | matmul.weight |  | 4194304 | 0 | 0 | 0 | 0 | 1.49e-08 | yes |
| 37 | n/a | matmul.bias |  | 4096 | 0 | 0 | 0 | 0 | 7.06e-06 | yes |
| 37 | n/a | group_norm.weight |  | 4096 | 0 | 0 | 0 | 0 | 1 | yes |
| 37 | n/a | group_norm.bias |  | 4096 | 4096 | 0 | 0 | 0 | None | yes |
| 37 | 20261026 | x | l2 | 33554432 | 2 | 0 | 0 | 0 | 1.48e-08 | yes |
| 37 | 20261154 | x | l2 | 33554432 | 4 | 0 | 0 | 0 | 9.43e-09 | yes |
| 88 | n/a | multiply_weight |  | 8192 | 0 | 0 | 0 | 0 | 4.92e-06 | yes |
| 88 | n/a | gemm.weight |  | 67108864 | 5 | 0 | 0 | 0 | 1.32e-09 | yes |
| 88 | n/a | gemm.bias |  | 8192 | 0 | 0 | 0 | 0 | 5.27e-07 | yes |
| 88 | n/a | group_norm.weight |  | 8192 | 0 | 0 | 0 | 0 | 1 | yes |
| 88 | n/a | group_norm.bias |  | 8192 | 8192 | 0 | 0 | 0 | None | yes |
| 88 | 20261026 | x | l2 | 8388608 | 0 | 0 | 0 | 0 | 2.27e-07 | yes |
| 88 | 20261154 | x | l2 | 8388608 | 0 | 0 | 0 | 0 | 6.87e-09 | yes |
| 94 | n/a | bias |  | 8192 | 0 | 0 | 0 | 0 | 4.92e-06 | yes |
| 94 | n/a | gemm.weight |  | 67108864 | 5 | 0 | 0 | 0 | 1.32e-09 | yes |
| 94 | n/a | gemm.bias |  | 8192 | 0 | 0 | 0 | 0 | 5.27e-07 | yes |
| 94 | n/a | groupnorm.weight |  | 8192 | 0 | 0 | 0 | 0 | 1 | yes |
| 94 | n/a | groupnorm.bias |  | 8192 | 8192 | 0 | 0 | 0 | None | yes |
| 94 | 20261026 | x | l2 | 8388608 | 0 | 0 | 0 | 0 | 2.27e-07 | yes |
| 94 | 20261154 | x | l2 | 8388608 | 0 | 0 | 0 | 0 | 6.87e-09 | yes |

### kernelbench_l2_norm_chain: L2 [15, 79]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 15 | n/a | conv_transpose.weight |  | 13824 | 0 | 0 | 0 | 0 | 3.89e-07 | yes |
| 15 | n/a | conv_transpose.bias |  | 32 | 0 | 0 | 0 | 0 | 0.00198 | yes |
| 15 | n/a | batch_norm.weight |  | 32 | 0 | 0 | 0 | 0 | 1 | yes |
| 15 | n/a | batch_norm.bias |  | 32 | 32 | 0 | 0 | 0 | None | yes |
| 15 | n/a | buffer:batch_norm.running_mean |  | 32 | 32 | 0 | 0 | 0 | None | yes |
| 15 | n/a | buffer:batch_norm.running_var |  | 32 | 0 | 0 | 0 | 0 | 1 | yes |
| 15 | 20261026 | x | l2 | 4194304 | 1 | 0 | 0 | 0 | 2.27e-07 | yes |
| 15 | 20261154 | x | l2 | 4194304 | 0 | 0 | 0 | 0 | 2.29e-07 | yes |
| 79 | n/a | multiplier |  | 16 | 0 | 0 | 0 | 0 | 0.063 | yes |
| 79 | n/a | conv.weight |  | 1296 | 0 | 0 | 0 | 0 | 5.35e-06 | yes |
| 79 | n/a | conv.bias |  | 16 | 0 | 0 | 0 | 0 | 0.000161 | yes |
| 79 | 20261026 | x | l2 | 6291456 | 0 | 0 | 0 | 0 | 2.29e-07 | yes |
| 79 | 20261154 | x | l2 | 6291456 | 0 | 0 | 0 | 0 | 9.32e-08 | yes |

### kernelbench_l2_activation_gemm: L2 [29, 81, 95]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 81 | n/a | gemm.weight |  | 67108864 | 5 | 0 | 0 | 0 | 1.32e-09 | yes |
| 81 | n/a | gemm.bias |  | 8192 | 0 | 0 | 0 | 0 | 5.27e-07 | yes |
| 81 | 20261026 | x | l2 | 8388608 | 0 | 0 | 0 | 0 | 2.27e-07 | yes |
| 81 | 20261154 | x | l2 | 8388608 | 0 | 0 | 0 | 0 | 6.87e-09 | yes |
| 95 | n/a | add_value |  | 8192 | 0 | 0 | 0 | 0 | 4.92e-06 | yes |
| 95 | n/a | matmul.weight |  | 67108864 | 5 | 0 | 0 | 0 | 1.32e-09 | yes |
| 95 | n/a | matmul.bias |  | 8192 | 0 | 0 | 0 | 0 | 5.27e-07 | yes |
| 95 | 20261026 | x | l2 | 8388608 | 0 | 0 | 0 | 0 | 2.27e-07 | yes |
| 95 | 20261154 | x | l2 | 8388608 | 0 | 0 | 0 | 0 | 6.87e-09 | yes |

### kernelbench_l2_61_77: L2 [61, 77]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 61 | n/a | conv_transpose.weight |  | 221184 | 0 | 0 | 0 | 0 | 1.4e-07 | yes |
| 61 | n/a | group_norm.weight |  | 128 | 0 | 0 | 0 | 0 | 1 | yes |
| 61 | n/a | group_norm.bias |  | 128 | 128 | 0 | 0 | 0 | None | yes |
| 61 | 20261026 | x | l2 | 33554432 | 3 | 0 | 0 | 0 | 2.13e-08 | yes |
| 61 | 20261154 | x | l2 | 33554432 | 4 | 0 | 0 | 0 | 3.92e-08 | yes |
| 77 | n/a | conv_transpose.weight |  | 1024000 | 0 | 0 | 0 | 0 | 5.65e-09 | yes |
| 77 | n/a | conv_transpose.bias |  | 128 | 0 | 0 | 0 | 0 | 8.85e-05 | yes |
| 77 | n/a | batch_norm.weight |  | 128 | 0 | 0 | 0 | 0 | 1 | yes |
| 77 | n/a | batch_norm.bias |  | 128 | 128 | 0 | 0 | 0 | None | yes |
| 77 | n/a | buffer:batch_norm.running_mean |  | 128 | 128 | 0 | 0 | 0 | None | yes |
| 77 | n/a | buffer:batch_norm.running_var |  | 128 | 0 | 0 | 0 | 0 | 1 | yes |
| 77 | 20261026 | x | l2 | 16777216 | 3 | 0 | 0 | 0 | 2.13e-08 | yes |
| 77 | 20261154 | x | l2 | 16777216 | 3 | 0 | 0 | 0 | 3.92e-08 | yes |

### kernelbench_l2_43: L2 [43]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 43 | n/a | conv.weight |  | 55296 | 0 | 0 | 0 | 0 | 2.88e-07 | yes |
| 43 | n/a | conv.bias |  | 64 | 0 | 0 | 0 | 0 | 0.00064 | yes |
| 43 | 20261026 | x | l2 | 67108864 | 1 | 0 | 0 | 0 | 2.68e-09 | yes |
| 43 | 20261154 | x | l2 | 67108864 | 4 | 0 | 0 | 0 | 6.87e-09 | yes |

### kernelbench_l2_phase_gelu: L2 [36, 93]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 36 | n/a | bias |  | 1 | 0 | 0 | 0 | 0 | 1.03 | yes |
| 36 | n/a | conv_transpose.weight |  | 73728 | 0 | 0 | 0 | 0 | 2.49e-07 | yes |
| 36 | n/a | conv_transpose.bias |  | 128 | 0 | 0 | 0 | 0 | 0.000258 | yes |
| 36 | 20261026 | x | l2 | 16777216 | 3 | 0 | 0 | 0 | 2.13e-08 | yes |
| 36 | 20261154 | x | l2 | 16777216 | 3 | 0 | 0 | 0 | 3.92e-08 | yes |
| 93 | n/a | conv_transpose.weight |  | 131072 | 0 | 0 | 0 | 0 | 1.82e-07 | yes |
| 93 | n/a | conv_transpose.bias |  | 128 | 0 | 0 | 0 | 0 | 0.00074 | yes |
| 93 | 20261026 | x | l2 | 33554432 | 1 | 0 | 0 | 0 | 4.07e-09 | yes |
| 93 | 20261154 | x | l2 | 33554432 | 2 | 0 | 0 | 0 | 2.97e-08 | yes |

### kernelbench_l2_phase_activations: L2 [2, 5, 16]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 2 | n/a | bias |  | 64 | 0 | 0 | 0 | 0 | 0.026 | yes |
| 2 | n/a | conv_transpose.weight |  | 36864 | 0 | 0 | 0 | 0 | 4.77e-07 | yes |
| 2 | n/a | conv_transpose.bias |  | 64 | 0 | 0 | 0 | 0 | 0.000448 | yes |
| 2 | 20261026 | x | l2 | 134217728 | 7 | 0 | 0 | 0 | 4.07e-09 | yes |
| 2 | 20261154 | x | l2 | 134217728 | 8 | 0 | 0 | 0 | 2.97e-08 | yes |
| 5 | n/a | bias |  | 64 | 0 | 0 | 0 | 0 | 0.00409 | yes |
| 5 | n/a | conv_transpose.weight |  | 65536 | 0 | 0 | 0 | 0 | 2.64e-07 | yes |
| 5 | n/a | conv_transpose.bias |  | 64 | 0 | 0 | 0 | 0 | 0.000244 | yes |
| 5 | 20261026 | x | l2 | 134217728 | 7 | 0 | 0 | 0 | 1.32e-08 | yes |
| 5 | 20261154 | x | l2 | 134217728 | 9 | 0 | 0 | 0 | 5.94e-09 | yes |
| 16 | n/a | conv_transpose.weight |  | 36864 | 0 | 0 | 0 | 0 | 4.77e-07 | yes |
| 16 | n/a | conv_transpose.bias |  | 64 | 0 | 0 | 0 | 0 | 0.000448 | yes |
| 16 | 20261026 | x | l2 | 134217728 | 7 | 0 | 0 | 0 | 4.07e-09 | yes |
| 16 | 20261154 | x | l2 | 134217728 | 8 | 0 | 0 | 0 | 2.97e-08 | yes |

### kernelbench_l2_conv_norm: L2 [17, 52]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 17 | n/a | conv.weight |  | 73728 | 0 | 0 | 0 | 0 | 3.53e-07 | yes |
| 17 | n/a | conv.bias |  | 128 | 0 | 0 | 0 | 0 | 0.000364 | yes |
| 17 | 20261026 | x | l2 | 134217728 | 7 | 0 | 0 | 0 | 4.07e-09 | yes |
| 17 | 20261154 | x | l2 | 134217728 | 8 | 0 | 0 | 0 | 2.97e-08 | yes |
| 52 | n/a | conv.weight |  | 73728 | 0 | 0 | 0 | 0 | 3.53e-07 | yes |
| 52 | n/a | conv.bias |  | 128 | 0 | 0 | 0 | 0 | 0.000364 | yes |
| 52 | n/a | bn.weight |  | 128 | 0 | 0 | 0 | 0 | 1 | yes |
| 52 | n/a | bn.bias |  | 128 | 128 | 0 | 0 | 0 | None | yes |
| 52 | n/a | buffer:bn.running_mean |  | 128 | 128 | 0 | 0 | 0 | None | yes |
| 52 | n/a | buffer:bn.running_var |  | 128 | 0 | 0 | 0 | 0 | 1 | yes |
| 52 | 20261026 | x | l2 | 67108864 | 4 | 0 | 0 | 0 | 4.07e-09 | yes |
| 52 | 20261154 | x | l2 | 67108864 | 7 | 0 | 0 | 0 | 3.5e-08 | yes |

### kernelbench_l2_activation_conv: L2 [4, 35, 46]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 4 | n/a | conv.weight |  | 73728 | 0 | 0 | 0 | 0 | 3.53e-07 | yes |
| 4 | n/a | conv.bias |  | 128 | 0 | 0 | 0 | 0 | 0.000364 | yes |
| 4 | 20261026 | x | l2 | 268435456 | 10 | 0 | 0 | 0 | 1.98e-09 | yes |
| 4 | 20261154 | x | l2 | 268435456 | 14 | 0 | 0 | 0 | 5.94e-09 | yes |
| 35 | n/a | conv.weight |  | 73728 | 0 | 0 | 0 | 0 | 3.53e-07 | yes |
| 35 | n/a | conv.bias |  | 128 | 0 | 0 | 0 | 0 | 0.000364 | yes |
| 35 | 20261026 | x | l2 | 134217728 | 7 | 0 | 0 | 0 | 4.07e-09 | yes |
| 35 | 20261154 | x | l2 | 134217728 | 8 | 0 | 0 | 0 | 2.97e-08 | yes |
| 46 | n/a | conv.weight |  | 73728 | 0 | 0 | 0 | 0 | 3.53e-07 | yes |
| 46 | n/a | conv.bias |  | 128 | 0 | 0 | 0 | 0 | 0.000364 | yes |
| 46 | 20261026 | x | l2 | 134217728 | 7 | 0 | 0 | 0 | 4.07e-09 | yes |
| 46 | 20261154 | x | l2 | 134217728 | 8 | 0 | 0 | 0 | 2.97e-08 | yes |

### kernelbench_l2_3d_activations: L2 [7, 47]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 7 | n/a | bias |  | 32 | 0 | 0 | 0 | 0 | 0.0116 | yes |
| 7 | n/a | conv.weight |  | 6912 | 0 | 0 | 0 | 0 | 7.79e-07 | yes |
| 7 | n/a | conv.bias |  | 32 | 0 | 0 | 0 | 0 | 0.00202 | yes |
| 7 | 20261026 | x | l2 | 67108864 | 4 | 0 | 0 | 0 | 4.07e-09 | yes |
| 7 | 20261154 | x | l2 | 67108864 | 7 | 0 | 0 | 0 | 3.5e-08 | yes |
| 47 | n/a | conv.weight |  | 55296 | 0 | 0 | 0 | 0 | 2.88e-07 | yes |
| 47 | n/a | conv.bias |  | 64 | 0 | 0 | 0 | 0 | 0.00064 | yes |
| 47 | 20261026 | x | l2 | 67108864 | 4 | 0 | 0 | 0 | 1.8e-08 | yes |
| 47 | 20261154 | x | l2 | 67108864 | 5 | 0 | 0 | 0 | 2.15e-08 | yes |

### kernelbench_l2_3d: L2 [48, 60]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 48 | n/a | scaling_factor |  | 16 | 0 | 0 | 0 | 0 | 0.063 | yes |
| 48 | n/a | bias |  | 16 | 0 | 0 | 0 | 0 | 0.00733 | yes |
| 48 | n/a | conv.weight |  | 1296 | 0 | 0 | 0 | 0 | 5.35e-06 | yes |
| 48 | n/a | conv.bias |  | 16 | 0 | 0 | 0 | 0 | 0.000161 | yes |
| 48 | 20261026 | x | l2 | 25165824 | 1 | 0 | 0 | 0 | 4.07e-09 | yes |
| 48 | 20261154 | x | l2 | 25165824 | 1 | 0 | 0 | 0 | 3.55e-08 | yes |
| 60 | n/a | conv_transpose.weight |  | 1296 | 0 | 0 | 0 | 0 | 2.32e-06 | yes |
| 60 | n/a | conv_transpose.bias |  | 16 | 0 | 0 | 0 | 0 | 6.98e-05 | yes |
| 60 | n/a | group_norm.weight |  | 16 | 0 | 0 | 0 | 0 | 1 | yes |
| 60 | n/a | group_norm.bias |  | 16 | 16 | 0 | 0 | 0 | None | yes |
| 60 | 20261026 | x | l2 | 6291456 | 0 | 0 | 0 | 0 | 2.29e-07 | yes |
| 60 | 20261154 | x | l2 | 6291456 | 0 | 0 | 0 | 0 | 9.32e-08 | yes |

### kernelbench_l2_11_19: L2 [11, 19]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 19 | n/a | conv_transpose.weight |  | 36864 | 0 | 0 | 0 | 0 | 4.77e-07 | yes |
| 19 | n/a | conv_transpose.bias |  | 64 | 0 | 0 | 0 | 0 | 0.000448 | yes |
| 19 | n/a | group_norm.weight |  | 64 | 0 | 0 | 0 | 0 | 1 | yes |
| 19 | n/a | group_norm.bias |  | 64 | 64 | 0 | 0 | 0 | None | yes |
| 19 | 20261026 | x | l2 | 536870912 | 19 | 0 | 0 | 0 | 5.82e-10 | yes |
| 19 | 20261154 | x | l2 | 536870912 | 23 | 0 | 0 | 0 | 5.94e-09 | yes |
| 11 | n/a | conv_transpose.weight |  | 204800 | 0 | 0 | 0 | 0 | 1.45e-07 | yes |
| 11 | n/a | conv_transpose.bias |  | 128 | 0 | 0 | 0 | 0 | 2.33e-05 | yes |
| 11 | n/a | batch_norm.weight |  | 128 | 0 | 0 | 0 | 0 | 1 | yes |
| 11 | n/a | batch_norm.bias |  | 128 | 128 | 0 | 0 | 0 | None | yes |
| 11 | n/a | group_norm.weight |  | 128 | 0 | 0 | 0 | 0 | 1 | yes |
| 11 | n/a | group_norm.bias |  | 128 | 128 | 0 | 0 | 0 | None | yes |
| 11 | n/a | buffer:batch_norm.running_mean |  | 128 | 128 | 0 | 0 | 0 | None | yes |
| 11 | n/a | buffer:batch_norm.running_var |  | 128 | 0 | 0 | 0 | 0 | 1 | yes |
| 11 | 20261026 | x | l2 | 33554432 | 0 | 0 | 0 | 0 | 4.13e-08 | yes |
| 11 | 20261154 | x | l2 | 33554432 | 2 | 0 | 0 | 0 | 6.17e-09 | yes |

### kernelbench_l2_10: L2 [10]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 10 | n/a | conv_transpose.weight |  | 36864 | 0 | 0 | 0 | 0 | 4.77e-07 | yes |
| 10 | n/a | conv_transpose.bias |  | 64 | 0 | 0 | 0 | 0 | 0.000448 | yes |
| 10 | 20261026 | x | l2 | 536870912 | 19 | 0 | 0 | 0 | 5.82e-10 | yes |
| 10 | 20261154 | x | l2 | 536870912 | 23 | 0 | 0 | 0 | 5.94e-09 | yes |

### kernelbench_l2_21 (extra): L2 [21]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 21 | n/a | bias |  | 32 | 0 | 0 | 0 | 0 | 0.0511 | yes |
| 21 | n/a | scale |  | 32 | 0 | 0 | 0 | 0 | 0.0236 | yes |
| 21 | n/a | conv.weight |  | 2304 | 0 | 0 | 0 | 0 | 5.68e-06 | yes |
| 21 | n/a | conv.bias |  | 32 | 0 | 0 | 0 | 0 | 0.000687 | yes |
| 21 | n/a | group_norm.weight |  | 32 | 0 | 0 | 0 | 0 | 1 | yes |
| 21 | n/a | group_norm.bias |  | 32 | 32 | 0 | 0 | 0 | None | yes |
| 21 | 20261026 | x | l2 | 67108864 | 4 | 0 | 0 | 0 | 4.07e-09 | yes |
| 21 | 20261154 | x | l2 | 67108864 | 4 | 0 | 0 | 0 | 2.97e-08 | yes |

### kernelbench_l2_25_87 (extra): L2 [25, 87]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 25 | n/a | conv.weight |  | 9216 | 0 | 0 | 0 | 0 | 9.54e-07 | yes |
| 25 | n/a | conv.bias |  | 64 | 0 | 0 | 0 | 0 | 0.00384 | yes |
| 25 | 20261026 | x | l2 | 134217728 | 7 | 0 | 0 | 0 | 4.07e-09 | yes |
| 25 | 20261154 | x | l2 | 134217728 | 8 | 0 | 0 | 0 | 2.97e-08 | yes |
| 87 | n/a | conv.weight |  | 4608 | 0 | 0 | 0 | 0 | 1.35e-06 | yes |
| 87 | n/a | conv.bias |  | 64 | 0 | 0 | 0 | 0 | 0.00106 | yes |
| 87 | 20261026 | x | l2 | 67108864 | 4 | 0 | 0 | 0 | 4.07e-09 | yes |
| 87 | 20261154 | x | l2 | 67108864 | 4 | 0 | 0 | 0 | 2.97e-08 | yes |

### kernelbench_l2_27 (extra): L2 [27]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 27 | n/a | conv.weight |  | 3072 | 0 | 0 | 0 | 0 | 8.26e-07 | yes |
| 27 | n/a | conv.bias |  | 16 | 0 | 0 | 0 | 0 | 0.00229 | yes |
| 27 | n/a | group_norm.weight |  | 16 | 0 | 0 | 0 | 0 | 1 | yes |
| 27 | n/a | group_norm.bias |  | 16 | 16 | 0 | 0 | 0 | None | yes |
| 27 | 20261026 | x | l2 | 50331648 | 0 | 0 | 0 | 0 | 1.32e-08 | yes |
| 27 | 20261154 | x | l2 | 50331648 | 2 | 0 | 0 | 0 | 6.17e-09 | yes |

### kernelbench_l2_32 (extra): L2 [32]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 32 | n/a | conv.weight |  | 73728 | 0 | 0 | 0 | 0 | 3.53e-07 | yes |
| 32 | n/a | conv.bias |  | 128 | 0 | 0 | 0 | 0 | 0.000364 | yes |
| 32 | 20261026 | x | l2 | 268435456 | 10 | 0 | 0 | 0 | 1.98e-09 | yes |
| 32 | 20261154 | x | l2 | 268435456 | 14 | 0 | 0 | 0 | 5.94e-09 | yes |

### kernelbench_l2_54 (extra): L2 [54]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 54 | n/a | multiplier |  | 64 | 0 | 0 | 0 | 0 | 0.026 | yes |
| 54 | n/a | conv.weight |  | 36864 | 0 | 0 | 0 | 0 | 4.77e-07 | yes |
| 54 | n/a | conv.bias |  | 64 | 0 | 0 | 0 | 0 | 0.000448 | yes |
| 54 | 20261026 | x | l2 | 268435456 | 10 | 0 | 0 | 0 | 1.98e-09 | yes |
| 54 | 20261154 | x | l2 | 268435456 | 14 | 0 | 0 | 0 | 5.94e-09 | yes |

### kernelbench_l2_67_73 (extra): L2 [67, 73]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 67 | n/a | conv.weight |  | 4608 | 0 | 0 | 0 | 0 | 1.35e-06 | yes |
| 67 | n/a | conv.bias |  | 64 | 0 | 0 | 0 | 0 | 0.00106 | yes |
| 67 | 20261026 | x | l2 | 67108864 | 4 | 0 | 0 | 0 | 4.07e-09 | yes |
| 67 | 20261154 | x | l2 | 67108864 | 4 | 0 | 0 | 0 | 2.97e-08 | yes |
| 73 | n/a | conv.weight |  | 4608 | 0 | 0 | 0 | 0 | 1.35e-06 | yes |
| 73 | n/a | conv.bias |  | 64 | 0 | 0 | 0 | 0 | 0.00106 | yes |
| 73 | n/a | bn.weight |  | 64 | 0 | 0 | 0 | 0 | 1 | yes |
| 73 | n/a | bn.bias |  | 64 | 64 | 0 | 0 | 0 | None | yes |
| 73 | n/a | buffer:bn.running_mean |  | 64 | 64 | 0 | 0 | 0 | None | yes |
| 73 | n/a | buffer:bn.running_var |  | 64 | 0 | 0 | 0 | 0 | 1 | yes |
| 73 | 20261026 | x | l2 | 16777216 | 1 | 0 | 0 | 0 | 4.06e-08 | yes |
| 73 | 20261154 | x | l2 | 16777216 | 0 | 0 | 0 | 0 | 3.55e-08 | yes |

### kernelbench_l2_90 (extra): L2 [90]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 90 | n/a | sum_tensor |  | 64 | 0 | 0 | 0 | 0 | 0.03 | yes |
| 90 | n/a | conv.weight |  | 13824 | 0 | 0 | 0 | 0 | 7.79e-07 | yes |
| 90 | n/a | conv.bias |  | 64 | 0 | 0 | 0 | 0 | 0.00342 | yes |
| 90 | 20261026 | x | l2 | 67108864 | 4 | 0 | 0 | 0 | 4.07e-09 | yes |
| 90 | 20261154 | x | l2 | 67108864 | 4 | 0 | 0 | 0 | 2.97e-08 | yes |

### kernelbench_l2_conv_epilogue (extra): L2 [1, 31]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | n/a | bias |  | 128 | 0 | 0 | 0 | 0 | 0.0102 | yes |
| 1 | n/a | conv.weight |  | 73728 | 0 | 0 | 0 | 0 | 3.53e-07 | yes |
| 1 | n/a | conv.bias |  | 128 | 0 | 0 | 0 | 0 | 0.000364 | yes |
| 1 | 20261026 | x | l2 | 134217728 | 7 | 0 | 0 | 0 | 4.07e-09 | yes |
| 1 | 20261154 | x | l2 | 134217728 | 8 | 0 | 0 | 0 | 2.97e-08 | yes |
| 31 | n/a | bias |  | 128 | 0 | 0 | 0 | 0 | 0.0102 | yes |
| 31 | n/a | conv.weight |  | 73728 | 0 | 0 | 0 | 0 | 3.53e-07 | yes |
| 31 | n/a | conv.bias |  | 128 | 0 | 0 | 0 | 0 | 0.000364 | yes |
| 31 | 20261026 | x | l2 | 134217728 | 7 | 0 | 0 | 0 | 4.07e-09 | yes |
| 31 | 20261154 | x | l2 | 134217728 | 8 | 0 | 0 | 0 | 2.97e-08 | yes |

### kernelbench_l2_dropout66 (extra): L2 [66]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 66 | n/a | matmul.weight |  | 268435456 | 18 | 0 | 0 | 0 | 9.31e-10 | yes |
| 66 | n/a | matmul.bias |  | 16384 | 0 | 0 | 0 | 0 | 2.32e-07 | yes |
| 66 | 20261026 | x | l2 | 2097152 | 0 | 0 | 0 | 0 | 7.11e-07 | yes |
| 66 | 20261154 | x | l2 | 2097152 | 0 | 0 | 0 | 0 | 5.1e-07 | no |
| 66 | 20261154 | x | l1 | 2097152 | 0 | 0 | 0 | 0 | 1.05e-06 | no |

### kernelbench_l2_layernorm_transposed (extra): L2 [3, 34]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 3 | n/a | sum_weight |  | 1 | 0 | 0 | 0 | 0 | 1 | yes |
| 3 | n/a | conv_transpose.weight |  | 55296 | 0 | 0 | 0 | 0 | 2.04e-07 | yes |
| 3 | n/a | conv_transpose.bias |  | 64 | 0 | 0 | 0 | 0 | 0.000453 | yes |
| 3 | n/a | norm.weight |  | 64 | 0 | 0 | 0 | 0 | 1 | yes |
| 3 | n/a | norm.bias |  | 64 | 64 | 0 | 0 | 0 | None | yes |
| 3 | 20261026 | x | l2 | 16777216 | 2 | 0 | 0 | 0 | 1.32e-08 | yes |
| 3 | 20261154 | x | l2 | 16777216 | 2 | 0 | 0 | 0 | 3.92e-08 | yes |
| 34 | n/a | conv_transpose.weight |  | 131072 | 0 | 0 | 0 | 0 | 1.29e-07 | yes |
| 34 | n/a | conv_transpose.bias |  | 64 | 0 | 0 | 0 | 0 | 0.000524 | yes |
| 34 | n/a | layer_norm.weight |  | 64 | 0 | 0 | 0 | 0 | 1 | yes |
| 34 | n/a | layer_norm.bias |  | 64 | 64 | 0 | 0 | 0 | None | yes |
| 34 | 20261026 | x | l2 | 16777216 | 2 | 0 | 0 | 0 | 1.32e-08 | yes |
| 34 | 20261154 | x | l2 | 16777216 | 2 | 0 | 0 | 0 | 3.92e-08 | yes |

### kernelbench_l2_lse_conv (extra): L2 [58, 42, 92, 43]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 42 | n/a | bias |  | 128 | 0 | 0 | 0 | 0 | 0.0102 | yes |
| 42 | n/a | conv_transpose.weight |  | 73728 | 0 | 0 | 0 | 0 | 2.49e-07 | yes |
| 42 | n/a | conv_transpose.bias |  | 128 | 0 | 0 | 0 | 0 | 0.000258 | yes |
| 42 | 20261026 | x | l2 | 268435456 | 8 | 0 | 0 | 0 | 2.68e-09 | yes |
| 42 | 20261154 | x | l2 | 268435456 | 7 | 0 | 0 | 0 | 8.15e-10 | yes |
| 43 | n/a | conv.weight |  | 55296 | 0 | 0 | 0 | 0 | 2.88e-07 | yes |
| 43 | n/a | conv.bias |  | 64 | 0 | 0 | 0 | 0 | 0.00064 | yes |
| 43 | 20261026 | x | l2 | 67108864 | 1 | 0 | 0 | 0 | 2.68e-09 | yes |
| 43 | 20261154 | x | l2 | 67108864 | 4 | 0 | 0 | 0 | 6.87e-09 | yes |
| 58 | n/a | bias |  | 1 | 0 | 0 | 0 | 0 | 0.623 | yes |
| 58 | n/a | conv_transpose.weight |  | 1296 | 0 | 0 | 0 | 0 | 2.32e-06 | yes |
| 58 | n/a | conv_transpose.bias |  | 16 | 0 | 0 | 0 | 0 | 6.98e-05 | yes |
| 58 | 20261026 | x | l2 | 6291456 | 0 | 0 | 0 | 0 | 2.29e-07 | yes |
| 58 | 20261154 | x | l2 | 6291456 | 0 | 0 | 0 | 0 | 9.32e-08 | yes |
| 92 | n/a | conv.weight |  | 4608 | 0 | 0 | 0 | 0 | 1.35e-06 | yes |
| 92 | n/a | conv.bias |  | 64 | 0 | 0 | 0 | 0 | 0.00106 | yes |
| 92 | n/a | group_norm.weight |  | 64 | 0 | 0 | 0 | 0 | 1 | yes |
| 92 | n/a | group_norm.bias |  | 64 | 64 | 0 | 0 | 0 | None | yes |
| 92 | 20261026 | x | l2 | 16777216 | 1 | 0 | 0 | 0 | 4.06e-08 | yes |
| 92 | 20261154 | x | l2 | 16777216 | 0 | 0 | 0 | 0 | 3.55e-08 | yes |

### kernelbench_l2_softmax_conv (extra): L2 [6, 13, 89]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 89 | n/a | subtract |  | 16 | 0 | 0 | 0 | 0 | 0.063 | yes |
| 89 | n/a | conv_transpose.weight |  | 1296 | 0 | 0 | 0 | 0 | 2.32e-06 | yes |
| 89 | n/a | conv_transpose.bias |  | 16 | 0 | 0 | 0 | 0 | 6.98e-05 | yes |
| 89 | 20261026 | x | l2 | 6291456 | 0 | 0 | 0 | 0 | 2.29e-07 | yes |
| 89 | 20261154 | x | l2 | 6291456 | 0 | 0 | 0 | 0 | 9.32e-08 | yes |
| 6 | n/a | conv.weight |  | 1296 | 0 | 0 | 0 | 0 | 5.35e-06 | yes |
| 6 | n/a | conv.bias |  | 16 | 0 | 0 | 0 | 0 | 0.000161 | yes |
| 6 | 20261026 | x | l2 | 6291456 | 0 | 0 | 0 | 0 | 2.29e-07 | yes |
| 6 | 20261154 | x | l2 | 6291456 | 0 | 0 | 0 | 0 | 9.32e-08 | yes |
| 13 | n/a | bias |  | 64 | 0 | 0 | 0 | 0 | 0.0151 | yes |
| 13 | n/a | conv_transpose.weight |  | 27648 | 0 | 0 | 0 | 0 | 2.75e-07 | yes |
| 13 | n/a | conv_transpose.bias |  | 64 | 0 | 0 | 0 | 0 | 0.000231 | yes |
| 13 | 20261026 | x | l2 | 134217728 | 5 | 0 | 0 | 0 | 1.8e-08 | yes |
| 13 | 20261154 | x | l2 | 134217728 | 5 | 0 | 0 | 0 | 4.77e-09 | yes |

### kernelbench_l2_softmax_tf32 (extra): L2 [38, 49, 91]

| problem | seed | tensor | scheme | words | zeros | raw subnormal | rna subnormal | split-lo subnormal | min nonzero abs | hash recorded |
|---|---|---|---|---|---|---|---|---|---|---|
| 38 | n/a | scale |  | 64 | 0 | 0 | 0 | 0 | 1 | yes |
| 38 | n/a | conv_transpose.weight |  | 55296 | 0 | 0 | 0 | 0 | 2.04e-07 | yes |
| 38 | n/a | conv_transpose.bias |  | 64 | 0 | 0 | 0 | 0 | 0.000453 | yes |
| 38 | 20261026 | x | l2 | 134217728 | 7 | 0 | 0 | 0 | 1.32e-08 | yes |
| 38 | 20261154 | x | l2 | 134217728 | 9 | 0 | 0 | 0 | 5.94e-09 | yes |
| 49 | n/a | conv_transpose.weight |  | 55296 | 0 | 0 | 0 | 0 | 2.04e-07 | yes |
| 49 | n/a | conv_transpose.bias |  | 64 | 0 | 0 | 0 | 0 | 0.000453 | yes |
| 49 | 20261026 | x | l2 | 8388608 | 2 | 0 | 0 | 0 | 2.13e-08 | yes |
| 49 | 20261154 | x | l2 | 8388608 | 2 | 0 | 0 | 0 | 3.92e-08 | yes |
| 91 | n/a | bias |  | 128 | 0 | 0 | 0 | 0 | 0.00387 | yes |
| 91 | n/a | conv_transpose.weight |  | 131072 | 0 | 0 | 0 | 0 | 1.82e-07 | yes |
| 91 | n/a | conv_transpose.bias |  | 128 | 0 | 0 | 0 | 0 | 0.00074 | yes |
| 91 | 20261026 | x | l2 | 33554432 | 1 | 0 | 0 | 0 | 4.07e-09 | yes |
| 91 | 20261154 | x | l2 | 33554432 | 2 | 0 | 0 | 0 | 2.97e-08 | yes |

Totals over all scanned tensor records: {'words': 38328326483, 'raw_subnormal': 0, 'rna_subnormal': 0, 'split_lo_subnormal': 0}
records with any subnormal: []
inputs without a recorded hash match: [(1, 67, 20261027, 'x', 'l1'), (1, 76, 20261026, 'x', 'l1'), (1, 76, 20261027, 'x', 'l1'), (1, 76, 20261154, 'x', 'l1'), (1, 50, 20261026, 'x', 'l1'), (1, 50, 20261027, 'x', 'l1'), (1, 50, 20261154, 'x', 'l1'), (1, 54, 20261154, 'x', 'l1'), (1, 55, 20261154, 'x', 'l1'), (1, 56, 20261154, 'x', 'l1'), (1, 59, 20261154, 'x', 'l1'), (1, 60, 20261154, 'x', 'l1'), (1, 62, 20261154, 'x', 'l1'), (1, 63, 20261154, 'x', 'l1'), (1, 66, 20261026, 'x', 'l1'), (1, 66, 20261027, 'x', 'l1'), (1, 66, 20261154, 'x', 'l1'), (1, 80, 20261154, 'x', 'l1'), (1, 57, 20261154, 'x', 'l1'), (1, 64, 20261154, 'x', 'l1'), (1, 58, 20261154, 'x', 'l1'), (1, 61, 20261154, 'x', 'l1'), (1, 70, 20261154, 'x', 'l1'), (1, 65, 20261154, 'x', 'l1'), (1, 68, 20261154, 'x', 'l1'), (1, 69, 20261154, 'x', 'l1'), (1, 73, 20261154, 'x', 'l1'), (1, 74, 20261154, 'x', 'l1'), (1, 77, 20261154, 'x', 'l1'), (1, 78, 20261154, 'x', 'l1'), (1, 79, 20261154, 'x', 'l1'), (1, 81, 20261154, 'x', 'l1'), (1, 87, 20261154, 'x', 'l1'), (2, 66, 20261154, 'x', 'l2'), (2, 66, 20261154, 'x', 'l1'), (1, 1, 42, 'A', 'cpu Generator(seed): rand A, rand B'), (1, 1, 42, 'B', 'cpu Generator(seed): rand A, rand B'), (1, 1, 731, 'B', 'cpu Generator(seed): rand A, rand B'), (1, 2, 42, 'A', 'cpu Generator(seed): rand A, rand B'), (1, 2, 42, 'B', 'cpu Generator(seed): rand A, rand B'), (1, 3, 42, 'A', 'cpu Generator(seed): rand A, rand B'), (1, 3, 42, 'B', 'cpu Generator(seed): rand A, rand B'), (1, 6, 42, 'A', 'cpu Generator(seed): rand A, rand B'), (1, 6, 42, 'B', 'cpu Generator(seed): rand A, rand B'), (1, 6, 731, 'A', 'cpu Generator(seed): rand A, rand B'), (1, 6, 731, 'B', 'cpu Generator(seed): rand A, rand B'), (1, 7, 42, 'A', 'cpu Generator(seed): rand A, rand B'), (1, 7, 42, 'B', 'cpu Generator(seed): rand A, rand B'), (1, 7, 731, 'A', 'cpu Generator(seed): rand A, rand B'), (1, 7, 731, 'B', 'cpu Generator(seed): rand A, rand B'), (1, 9, 42, 'A', 'cpu Generator(seed): rand A, rand B'), (1, 9, 42, 'B', 'cpu Generator(seed): rand A, rand B'), (1, 9, 731, 'A', 'cpu Generator(seed): rand A, rand B'), (1, 9, 731, 'B', 'cpu Generator(seed): rand A, rand B'), (1, 10, 42, 'A', 'cpu Generator(seed): rand A, rand B'), (1, 10, 42, 'B', 'cpu Generator(seed): rand A, rand B'), (1, 11, 42, 'A', 'cpu Generator(seed): rand A, rand B'), (1, 11, 42, 'B', 'cpu Generator(seed): rand A, rand B'), (1, 13, 42, 'A', 'cpu Generator(seed): rand A, rand B'), (1, 13, 42, 'B', 'cpu Generator(seed): rand A, rand B'), (1, 13, 731, 'A', 'cpu Generator(seed): rand A, rand B'), (1, 13, 731, 'B', 'cpu Generator(seed): rand A, rand B'), (1, 16, 42, 'A', 'cpu Generator(seed): rand A, rand B'), (1, 16, 42, 'B', 'cpu Generator(seed): rand A, rand B'), (1, 18, 42, 'A', 'cpu Generator(seed): rand A, rand B'), (1, 18, 42, 'B', 'cpu Generator(seed): rand A, rand B')]
