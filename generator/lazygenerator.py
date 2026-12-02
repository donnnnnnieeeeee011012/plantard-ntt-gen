from generator import NTTGenerator
import click

@click.command(context_settings=dict(help_option_names=['-h', '--help']))
@click.option('-p', '--params', type=str, default=None,
              help='Parameters in format: "q=... n=... omega=..."')
@click.option('-o','--output',type=str,default=None,
              help="Output file path")
@click.option('-b', '--backend', type=click.Choice(['jasmin', 'c']), default=None,
              help="Output backend: jasmin (default) or c (auto-selected for large q)")
def lazygenerator(params,output, backend):
    """Lazy NTT Generator"""
    
    if params is None and output is None:
        ctx = click.get_current_context()
        click.echo(ctx.get_help())
        ctx.exit()
    
    # Parse parameters
    param_dict = {}
    try:
        for item in params.split():
            key, value = item.split('=')
            param_dict[key] = int(value)
    except ValueError as e:
        click.echo(f"Error: Invalid parameter format. Expected integers.", err=True)
        click.echo(f"Example: q=12289 n=1024 omega=1753\n", err=True)
        ctx = click.get_current_context()
        click.echo(ctx.get_help())
        ctx.exit(1)

    required_param = ['q','n','omega']
    missing_param = [key for key in required_param if key not in param_dict]
    if missing_param:
        click.echo(f"Error: Missing required parameters: {', '.join(missing_param)}", err=True)
        click.echo(f"Required: q=... n=... omega=...", err=True)
        click.echo(f"You provided: {' '.join(f'{k}={v}' for k, v in param_dict.items())}\n", err=True)
        ctx = click.get_current_context()
        click.echo(ctx.get_help())
        ctx.exit(1)

    try:
        generator = NTTGenerator(param_dict)
        generator.generate(output, backend = backend)
    except ValueError as e:
        click.echo(f"Error: {e}", err=True)
        ctx = click.get_current_context()
        click.echo(ctx.get_help())
        ctx.exit(1)

if __name__ == '__main__':
    lazygenerator()