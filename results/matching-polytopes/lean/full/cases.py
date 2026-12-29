"""Generate one kernel check per dilation, with bounded batches for small t."""
from pathlib import Path
from hashlib import sha256
import sys


def batches():
    start = 0
    while start <= 520:
        stop = min(521, start + (10 if start < 70 else max(1, 320 // start)))
        yield start, stop
        start = stop


def main(out):
    out.mkdir(parents=True, exist_ok=True)
    inputs = []
    for start, stop in batches():
        lines = ['import Counts', 'namespace LS', 'set_option maxRecDepth 100000',
                 'set_option maxHeartbeats 20000000', '']
        for i in range(start, stop):
            lines.append(f'theorem ok{i} : valid {i} n{i} = true := by decide +kernel')
        lines.append('end LS')
        output = out / f'Block{start:03}.lean'
        output.write_text('\n'.join(lines) + '\n')
        inputs.append(f'{sha256(output.read_bytes()).hexdigest()}  Cases/{output.name}\n')
    return ''.join(inputs)


if __name__ == '__main__':
    print(main(Path(sys.argv[1])), end='')
